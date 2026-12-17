/*
 * dbtl_check.c : independent checker for the "DBTL" statement used by the
 * swarm's split-graph reduction (Erdos #167 / Tuza for split graphs).
 *
 *   DBTL(H):  tau_bip(H) <= 2 * nu_3(H)
 *
 * where tau_bip(H) = |E(H)| - maxcut(H) (fewest edges whose deletion makes H
 * bipartite) and nu_3(H) = max number of pairwise edge-disjoint triangles.
 * The reduction needs DBTL for every graph H on k vertices with
 * 2|E(H)| > C(k,2).
 *
 * Input: graph6 lines on stdin (e.g. from nauty geng), n <= 11 (edge masks
 * fit in 64 bits). For each graph it computes tau_bip exactly (Gray-code walk
 * over all 2^(n-1) bipartitions) and decides whether a triangle packing of size
 * need = ceil(tau_bip/2) exists (exact DFS). A graph without such a packing is
 * a DBTL violation and is printed.
 *
 * Options:
 *   -t   also decide tightness (tau_bip == 2*nu_3) by testing for a packing of
 *        size tau_bip/2 + 1 when tau_bip is even and > 0.
 *   -s   print every graph with tau_bip > 0 and slack 2*nu - tau_bip <= 1 ("NEAR").
 *   -a   do not skip sparse graphs (by default graphs with 2m <= C(n,2) are
 *        skipped; -a is used for the negative-control run).
 *
 * Written from scratch for this audit; shares no code with the swarm's probes.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 11
#define MAXE 55
#define MAXT 165

static int n, m;
static int eid[MAXN][MAXN];
static int eu[MAXE], ev[MAXE];
static uint32_t adj[MAXN];
static int nt;
static uint64_t tmask[MAXT];     /* edge mask of triangle */
static int tri_of_edge_cnt[MAXE];
static int tri_of_edge[MAXE][MAXN];

static int parse_g6(const char *s) {
    n = s[0] - 63;
    if (n < 1 || n > MAXN) return -1;
    int k = 0;
    const char *p = s + 1;
    int bitpos = 6, cur = 0;
    memset(adj, 0, sizeof adj);
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bitpos == 6) { cur = *p++ - 63; bitpos = 0; }
            int b = (cur >> (5 - bitpos)) & 1;
            bitpos++;
            if (b) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
            k++;
        }
    return 0;
}

static void build(void) {
    m = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (adj[i] >> j & 1) { eid[i][j] = eid[j][i] = m; eu[m] = i; ev[m] = j; m++; }
    nt = 0;
    memset(tri_of_edge_cnt, 0, sizeof tri_of_edge_cnt);
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++) if (adj[a] >> b & 1)
            for (int c = b + 1; c < n; c++) if ((adj[a] >> c & 1) && (adj[b] >> c & 1)) {
                int e1 = eid[a][b], e2 = eid[a][c], e3 = eid[b][c];
                tmask[nt] = (1ull << e1) | (1ull << e2) | (1ull << e3);
                tri_of_edge[e1][tri_of_edge_cnt[e1]++] = nt;
                tri_of_edge[e2][tri_of_edge_cnt[e2]++] = nt;
                tri_of_edge[e3][tri_of_edge_cnt[e3]++] = nt;
                nt++;
            }
}

/* exact tau_bip via Gray code over side masks of vertices 0..n-2 (vertex n-1 fixed on side 0) */
static int tau_bip(void) {
    uint32_t side = 0;          /* bit v = 1 means v on side 1 */
    int mono = m;               /* all on side 0: every edge monochromatic */
    int best = mono;
    uint32_t lim = 1u << (n - 1);
    for (uint32_t g = 1; g < lim; g++) {
        int v = __builtin_ctz(g);
        /* flipping v: edges to same-side neighbours become cut, edges to other side become mono */
        uint32_t same = (side >> v & 1) ? side : ~side;
        same &= adj[v];
        int s = __builtin_popcount(same);
        int o = __builtin_popcount(adj[v]) - s;
        mono += o - s;
        side ^= 1u << v;
        if (mono < best) best = mono;
    }
    return best;
}

/* does a packing of `need` triangles exist using only edges in `avail`? */
static long long nodes;
static int pack(uint64_t avail, int need) {
    if (need <= 0) return 1;
    nodes++;
    /* upper bound: count of triangles still fully available, and edges/3 */
    if (__builtin_popcountll(avail) < 3 * need) return 0;
    /* choose the available edge lying in the fewest live triangles (>0) */
    int beste = -1, bestc = 1 << 30, live = 0;
    uint64_t a = avail;
    uint64_t live_edges = 0;
    while (a) {
        int e = __builtin_ctzll(a); a &= a - 1;
        int c = 0;
        for (int i = 0; i < tri_of_edge_cnt[e]; i++)
            if ((tmask[tri_of_edge[e][i]] & avail) == tmask[tri_of_edge[e][i]]) c++;
        if (c > 0) { live_edges |= 1ull << e; live++; if (c < bestc) { bestc = c; beste = e; } }
    }
    if (beste < 0) return 0;
    if (__builtin_popcountll(live_edges) < 3 * need) return 0;
    /* branch: beste is in one of its live triangles, or beste is unused */
    for (int i = 0; i < tri_of_edge_cnt[beste]; i++) {
        uint64_t t = tmask[tri_of_edge[beste][i]];
        if ((t & avail) == t && pack(live_edges & ~t, need - 1)) return 1;
    }
    return pack(live_edges & ~(1ull << beste), need);
}

int main(int argc, char **argv) {
    int tight_mode = 0, all_mode = 0, near_mode = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-t")) tight_mode = 1;
        else if (!strcmp(argv[i], "-s")) near_mode = 1;
        else if (!strcmp(argv[i], "-a")) all_mode = 1;
    }
    char line[256];
    long long total = 0, dense = 0, viol = 0, tight = 0, tight_nonzero = 0;
    int maxtau = 0;
    long long hist_tau[64] = {0};
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '>' || line[0] == '\n') continue;
        line[strcspn(line, "\r\n")] = 0;
        if (parse_g6(line)) { fprintf(stderr, "bad line %s\n", line); return 2; }
        total++;
        build();
        int dense_ok = 2 * m > n * (n - 1) / 2;
        if (!dense_ok && !all_mode) continue;
        if (dense_ok) dense++;
        int t = tau_bip();
        if (t > maxtau) maxtau = t;
        hist_tau[t < 63 ? t : 63]++;
        int need = (t + 1) / 2;
        uint64_t all = (m == 64) ? ~0ull : ((1ull << m) - 1);
        if (!pack(all, need)) {
            viol++;
            printf("VIOLATION %s n=%d m=%d dense=%d tau_bip=%d nu<%d\n", line, n, m, dense_ok, t, need);
            continue;
        }
        if (near_mode && t > 0) {
            /* slack 2*nu - tau_bip <= 1  <=>  no packing of size floor((t+1)/2)+1 */
            if (!pack(all, (t + 1) / 2 + 1)) printf("NEAR %s m=%d tau_bip=%d\n", line, m, t);
        }
        if (tight_mode && t % 2 == 0) {
            if (!pack(all, t / 2 + 1)) { tight++; if (t > 0) { tight_nonzero++; printf("TIGHT %s m=%d tau_bip=%d nu=%d\n", line, m, t, t / 2); } }
        }
    }
    printf("SUMMARY total_read=%lld dense=%lld violations=%lld tight=%lld tight_nonzero=%lld max_tau_bip=%d pack_nodes=%lld\n",
           total, dense, viol, tight, tight_nonzero, maxtau, nodes);
    printf("TAU_HIST");
    for (int i = 0; i <= maxtau && i < 64; i++) printf(" %d:%lld", i, hist_tau[i]);
    printf("\n");
    return 0;
}
