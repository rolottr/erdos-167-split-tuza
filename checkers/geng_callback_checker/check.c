#include "gtools.h"
#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>

enum { limit = 11, maxcuts = 1 << (limit-1), maxtri = 165 };
typedef uint64_t Mask;
static Mask edge[limit][limit], mono[maxcuts];
static int cut_count, multiplier, include_sparse;
static uint64_t generated, dense, tight, zero_tight, violations;

static int weight(Mask m) { return __builtin_popcountll(m); }

static void setup(int n)
{
    assert(n >= 1 && n <= limit);
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i)
            edge[i][j] = edge[j][i] = UINT64_C(1) << (j*(j-1)/2 + j-1-i);

    // Fix the last vertex outside. Try balanced cuts first.
    for (int imbalance = 0; imbalance <= n; ++imbalance)
        for (int side = 0; side < (1 << (n-1)); ++side) {
            if (abs(2*weight(side)-n) != imbalance) continue;
            Mask m = 0;
            for (int j = 1; j < n; ++j)
                for (int i = 0; i < j; ++i)
                    if ((((side >> i) ^ (side >> j)) & 1) == 0) m |= edge[i][j];
            mono[cut_count++] = m;
        }
    assert(cut_count == (1 << (n-1)));
    multiplier = getenv("DBTL_MUTANT") ? 1 : 2;
    include_sparse = getenv("DBTL_ALL") != NULL;
}

// Each successful step removes the three edges of a present triangle.
static int greedy(const graph *g, int n)
{
    graph row[limit];
    memcpy(row, g, n*sizeof(*g));
    int total = 0;
    for (int i = 0; i < n; ++i) {
        graph candidates = row[i];
        while (candidates) {
            int j = __builtin_clz(candidates);
            candidates &= ~bit[j];
            graph common = row[i] & row[j];
            if (!common) continue;
            int k = __builtin_clz(common);
            row[i] &= ~(bit[j] | bit[k]);
            row[j] &= ~(bit[i] | bit[k]);
            row[k] &= ~(bit[i] | bit[j]);
            candidates &= ~bit[k];
            ++total;
        }
    }
    return total;
}

// Enumerate disjoint subfamilies in increasing index order.
static int reaches(const Mask *tri, int count, Mask free_edges, int need)
{
    if (need <= 0) return 1;
    if (weight(free_edges) < 3*need) return 0;
    for (int i = 0; i <= count-need; ++i) {
        Mask t = tri[i];
        if ((free_edges & t) == t &&
            reaches(tri+i+1, count-i-1, free_edges ^ t, need-1)) return 1;
    }
    return 0;
}

void check_graph(FILE *out, graph *g, int n)
{
    (void)out;
    if (!generated) setup(n);
    ++generated;
    Mask edges = 0;
    for (int j = 1; j < n; ++j)
        edges |= (Mask)(g[j] >> (32-j)) << (j*(j-1)/2);
    int m = weight(edges);
    if (2*m > n*(n-1)/2) ++dense;
    else if (!include_sparse) return;

    int lower = greedy(g, n);
    int tau = m;
    for (int a = 0; a < cut_count; ++a) {
        int cost = weight(edges & mono[a]);
        if (cost < multiplier*lower) return;
        if (cost < tau) tau = cost;
    }
    Mask tri[maxtri];
    int count = 0;
    for (int k = 2; k < n; ++k)
        for (int j = 1; j < k; ++j) {
            if (!(edges & edge[j][k])) continue;
            for (int i = 0; i < j; ++i) {
                Mask t = edge[i][j] | edge[i][k] | edge[j][k];
                if ((edges & t) == t) tri[count++] = t;
            }
        }
    if (reaches(tri, count, edges, tau/multiplier+1)) return;
    if (tau % multiplier == 0 &&
        (lower == tau/multiplier || reaches(tri, count, edges, tau/multiplier))) {
        if (tau) {
            ++tight;
            printf("tight n=%d edges=%" PRIx64 " tau=%d\n", n, edges, tau);
        }
        else ++zero_tight;
    } else {
        ++violations;
        fprintf(stderr, "violation n=%d edges=%" PRIx64 " tau=%d\n", n, edges, tau);
    }
}

void summary(nauty_counter emitted, double seconds)
{
    assert((uint64_t)emitted == generated);
    printf("generated=%" PRIu64 " dense=%" PRIu64 " positive_tight=%" PRIu64
           " zero_tight=%" PRIu64 " violations=%" PRIu64 " cpu_seconds=%.2f\n",
           generated,dense,tight,zero_tight,violations,seconds);
}
