// nauty 2.8.9 geng PRUNE and OUTPROC. Generate complements so the latest
// vertex is minimum-degree in the graph being tested.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <string>
extern "C" int generate(int, char **);
using Rows = std::array<unsigned, 31>;
int pop(unsigned x) {
    return __builtin_popcount(x);
}
int first(unsigned x) {
    return __builtin_ctz(x);
}
bool weak_only = false, strong_fail_only = false, degree_average = false, extension_test = false,
     waterfill = false, previous_weak = false, previous_strong = false;
int partial_budget = 0, remaining_nodes = 0, min_r = 0, max_r = 160;
bool bounded = false;
long long calls[32]{}, survive[32]{}, hits = 0;
unsigned reverse32(unsigned x) {
    x = ((x & 0x55555555) << 1) | ((x >> 1) & 0x55555555);
    x = ((x & 0x33333333) << 2) | ((x >> 2) & 0x33333333);
    x = ((x & 0x0f0f0f0f) << 4) | ((x >> 4) & 0x0f0f0f0f);
    return __builtin_bswap32(x);
}
int greedy(Rows a, int n, Rows *leave = nullptr) {
    int p = 0;
    for (int u = 0; u < n; ++u) {
        unsigned rest = a[u] & (~0u << (u + 1));
        while (rest) {
            int v = first(rest);
            rest &= rest - 1;
            unsigned ws = rest & a[v];
            if (!ws)
                continue;
            int w = first(ws);
            rest ^= 1u << w;
            a[v] ^= 1u << w;
            a[w] ^= 1u << v;
            if (leave) {
                (*leave)[u] ^= (1u << v) | (1u << w);
                (*leave)[v] ^= (1u << u) | (1u << w);
                (*leave)[w] ^= (1u << u) | (1u << v);
            }
            ++p;
        }
    }
    return p;
}
bool pack(Rows &a, int n, int need, unsigned *proof) {
    if (need <= 0)
        return true;
    if (bounded && --remaining_nodes < 0)
        return false;
    int least = n + 1, u = -1, v = -1, eligible = 0;
    Rows supported{};
    for (int i = 0; i < n; ++i)
        for (unsigned b = a[i] & (~0u << (i + 1)); b; b &= b - 1) {
            int j = first(b), k = pop(a[i] & a[j]);
            if (!k)
                continue;
            ++eligible;
            ++supported[i];
            ++supported[j];
            if (k < least) {
                least = k;
                u = i;
                v = j;
            }
        }
    if (eligible < 3 * need)
        return false;
    int pairs = 0;
    for (int i = 0; i < n; ++i)
        pairs += supported[i] / 2;
    if (pairs < 3 * need)
        return false;
    auto flip = [&](int i, int j) {
        a[i] ^= 1u << j;
        a[j] ^= 1u << i;
    };
    flip(u, v);
    for (unsigned b = a[u] & a[v]; b; b &= b - 1) {
        int w = first(b);
        flip(u, w);
        flip(v, w);
        bool ok = pack(a, n, need - 1, proof + 1);
        flip(v, w);
        flip(u, w);
        if (ok) {
            *proof = (1u << u) | (1u << v) | (1u << w);
            flip(u, v);
            return true;
        }
    }
    bool ok = pack(a, n, need, proof);
    flip(u, v);
    return ok;
}
int independent(const Rows &a, unsigned vertices) {
    if (!vertices)
        return 0;
    int pivot = -1, degree = 0;
    for (unsigned s = vertices; s; s &= s - 1) {
        int v = first(s), d = pop(a[v] & vertices);
        if (d > degree) {
            pivot = v;
            degree = d;
        }
    }
    if (!degree)
        return pop(vertices);
    unsigned other = vertices ^ (1u << pivot);
    return std::max(independent(a, other), 1 + independent(a, other & ~a[pivot]));
}
// With a saturated packing in the parent, new neighbors must be independent
// in the graph F of edges already avoidable by parent maximum packings.
bool excludes_saturated(Rows &a, int n, int N, int m, const Rows &deg, int threshold, int cap) {
    if (n == N || cap < 1 || cap > 24)
        return false;
    bool old_bound = bounded;
    bounded = true;
    remaining_nodes = cap <= 4 ? 100 : 24;
    unsigned witness[25]{};
    if (!pack(a, n, cap, witness)) {
        bounded = old_bound;
        return false;
    }
    Rows f = a;
    for (int q = 0; q < cap; ++q)
        for (unsigned s = witness[q]; s; s &= s - 1) {
            int i = first(s);
            for (unsigned rem = s & (s - 1); rem; rem &= rem - 1) {
                int j = first(rem);
                a[i] ^= 1u << j;
                a[j] ^= 1u << i;
                remaining_nodes = cap <= 4 ? 100 : 24;
                unsigned alternative[25]{};
                if (!pack(a, n, cap, alternative)) {
                    f[i] ^= 1u << j;
                    f[j] ^= 1u << i;
                }
                a[i] ^= 1u << j;
                a[j] ^= 1u << i;
            }
        }
    bounded = old_bound;
    int pair_min = 10000, tri_min = 10000, delta = n;
    for (int i = 0; i < n; ++i) {
        delta = std::min(delta, (int)deg[i]);
        for (unsigned s = f[i] & (~0u << (i + 1)); s; s &= s - 1) {
            int j = first(s);
            pair_min = std::min(pair_min, int(deg[i] + deg[j]));
            for (unsigned cs = f[i] & f[j] & (~0u << (j + 1)); cs; cs &= cs - 1)
                tri_min = std::min(tri_min, int(deg[i] + deg[j] + deg[first(cs)]));
        }
    }
    unsigned all = (1u << n) - 1;
    int alpha = independent(f, all), extra = 0;
    for (int j = 1; j <= N - n; ++j) {
        int d =
            std::min({n + j - 1, delta + j, alpha + j - 1, (pair_min + j) / 2, (tri_min + j) / 3});
        extra += d;
    }
    if (m + extra - cap < threshold)
        return true;
    // Vertex-disjoint triangles certify an upper bound on the size of an induced bipartite set.
    int bip = n;
    for (unsigned s = all; s; s &= s - 1) {
        int i = first(s);
        for (unsigned pairs = f[i] & s; pairs; pairs &= pairs - 1) {
            int j = first(pairs);
            unsigned rest = f[i] & f[j] & s;
            if (rest) {
                s &= ~((1u << j) | (1u << first(rest)));
                --bip;
                break;
            }
        }
    }
    int w = N - n, upper = 0;
    for (int p = 0; 2 * p <= w; ++p)
        upper = std::max(upper, p * (w - p) + p * bip + (w - 2 * p) * alpha);
    return m + upper - cap < threshold;
}
int trial(const Rows &a, int n, int m, unsigned *result) {
    unsigned side = 0;
    for (int i = n - 1; i >= 0; --i) {
        unsigned row = a[i] & (~0u << (i + 1));
        if (2 * pop(row & side) <= pop(row))
            side |= 1u << i;
    }
    for (int i = 0; i < n; ++i) {
        if (2 * pop(a[i] & ((side >> i & 1) ? side : ~side)) > pop(a[i]))
            side ^= 1u << i;
    }
    *result = side;
    for (unsigned b = side; b; b &= b - 1)
        m -= pop(a[first(b)] & ~side);
    return m;
}
std::string code(const Rows &a, int n) {
    std::string out(1, char(63 + n));
    int bits = 0, v = 0;
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i) {
            v = 2 * v + ((a[i] >> j) & 1);
            if (++bits == 6) {
                out += char(v + 63);
                v = bits = 0;
            }
        }
    if (bits)
        out += char(63 + (v << (6 - bits)));
    return out;
}
// Greedily raising the d lowest old degrees maximizes every truncated
// degree sum sum(min(t,degree)). This dominates all minimum-degree extensions.
void degree_envelope(Rows degrees, int n, int N, Rows &caps, int &added, int &cost) {
    added = cost = 0;
    for (int k = n; k < N; ++k) {
        std::sort(degrees.begin(), degrees.begin() + k);
        int delta = degrees[0];
        int mult = std::upper_bound(degrees.begin(), degrees.begin() + k, unsigned(delta)) -
                   degrees.begin();
        int d = std::min(k, delta + int(mult <= delta + 1));
        for (int i = 0; i < d; ++i)
            ++degrees[i];
        degrees[k] = d;
        caps[k - n + 1] = d;
        added += d;
        cost += d / 2;
    }
}
int matching(const Rows &a, unsigned s) {
    int result = 0;
    while (s) {
        int i = first(s);
        s ^= 1u << i;
        unsigned others = a[i] & s;
        if (others) {
            s ^= 1u << first(others);
            ++result;
        }
    }
    return result;
}
struct Snapshot {
    Rows raw{}, leave{}, graph{};
    std::array<unsigned, 5> other_cuts{};
    int cut_count = 0;
    unsigned cut = 0;
    int m = 0, b = 0, r = 0;
    bool valid = false;
};
Snapshot saved[32];
bool parent_cache = false, enhanced = false;
// Include the anchor vertex in shore comparisons only via complement symmetry.
int extend_cut(unsigned neighbors, unsigned cut) {
    int on = pop(neighbors & cut);
    return std::min(on, pop(neighbors) - on);
}
int first_cached_child = 0;
int cache_start(int N) {
    return first_cached_child ? first_cached_child : N - 3;
}
extern "C" int pre(unsigned *g, int n, int N) {
    if (!parent_cache || n < cache_start(N))
        return 0;
    const auto &h = saved[n - 1];
    if (!h.valid)
        return 0;
    unsigned oldmask = ~0u << (32 - (n - 1));
    for (int i = 0; i < n - 1; ++i)
        if ((g[i] & oldmask) != h.raw[i])
            return 0;
    unsigned old = (1u << (n - 1)) - 1;
    unsigned neighbors = old & ~reverse32(g[n - 1]);
    int d = pop(neighbors), m = h.m + d, p = h.r + matching(h.leave, neighbors);
    int inc = pop(neighbors & h.cut);
    int b = h.b + std::min(inc, d - inc), added = 0, cost = 0;
    if (enhanced)
        for (int i = 0; i < h.cut_count; ++i)
            b = std::min(b, h.b + extend_cut(neighbors, h.other_cuts[i]));
    for (int j = 1; j <= N - n; ++j) {
        int degree = std::min({n + j - 1, d + j, 2 * (m + added) / (n + j - 2)});
        added += degree;
        cost += degree / 2;
    }
    int threshold =
        weak_only ? N * (N - 1) / 4 + 1 : (N - 1) * (N - 1) / 4 + 2 * int(strong_fail_only);
    return m + added - std::max(min_r, p) < threshold || b + cost <= 2 * std::max(min_r, p);
}
// Returns true only for an unresolved partial graph or an exact full hit.
bool investigate(Rows &a, int n, int N, bool emit) {
    int m = 0, delta = n, mults = 0;
    Rows deg{};
    for (int i = 0; i < n; ++i) {
        deg[i] = pop(a[i]);
        m += deg[i];
        delta = std::min(delta, (int)deg[i]);
    }
    m /= 2;
    for (int i = 0; i < n; ++i)
        mults += (int)deg[i] == delta;
    const int threshold =
        weak_only ? N * (N - 1) / 4 + 1 : (N - 1) * (N - 1) / 4 + 2 * int(strong_fail_only);
    int added = 0, cost = 0;
    Rows degree_cap{};
    for (int j = 1; j <= N - n; ++j) {
        int d = std::min(n + j - 1, delta + j - int(mults > delta + 1));
        if (degree_average)
            d = std::min(d, 2 * (m + added) / (n + j - 2));
        added += d;
        cost += d / 2;
        degree_cap[j] = d;
    }
    if (m + added < threshold + min_r)
        return false;
    Rows leave = a;
    int p = greedy(
        a, n, (enhanced || extension_test || previous_weak || previous_strong) ? &leave : nullptr);
    Rows actual_leave = leave;
    const auto &parent = saved[n - 1];
    unsigned old = (1u << (n - 1)) - 1;
    bool use_parent = enhanced && parent_cache && n >= cache_start(N) && parent.valid;
    if (use_parent)
        for (int j = 0; j < n - 1; ++j)
            if ((a[j] & old) != parent.graph[j]) {
                use_parent = false;
                break;
            }
    if (use_parent) {
        Rows child = parent.leave;
        unsigned neighbors = a[n - 1];
        child[n - 1] = neighbors;
        for (unsigned s = neighbors; s; s &= s - 1)
            child[first(s)] |= 1u << (n - 1);
        int inherited = parent.r;
        for (unsigned s = neighbors; s;) {
            int u = first(s);
            s ^= 1u << u;
            unsigned ws = child[u] & s;
            if (!ws)
                continue;
            int w = first(ws);
            s ^= 1u << w;
            child[u] ^= (1u << w) | (1u << (n - 1));
            child[w] ^= (1u << u) | (1u << (n - 1));
            child[n - 1] ^= (1u << u) | (1u << w);
            ++inherited;
        }
        if (inherited > p) {
            p = inherited;
            actual_leave = leave = child;
        }
    }
    int target = m + added - threshold + 1;
    if (p >= target || p > max_r)
        return false;
    unsigned bestmask = 0;
    int best = trial(a, n, m, &bestmask);
    if (use_parent)
        for (int i = -1; i < parent.cut_count; ++i) {
            unsigned shore = i < 0 ? parent.cut : parent.other_cuts[i];
            unsigned ns = a[n - 1];
            int on = pop(shore & ns), off = pop(ns) - on;
            int candidate = parent.b + std::min(on, off);
            if (candidate < best) {
                best = candidate;
                bestmask = shore | (unsigned(on < off) << (n - 1));
            }
        }
    if (best + cost <= 2 * std::max(p, min_r))
        return false;
    if (extension_test && n < N) {
        int added_after = 0, cost_after = 0;
        for (int j = 1; j <= N - n; ++j) {
            int pairs = 0;
            unsigned free = (1u << n) - 1;
            while (free) {
                int u = first(free);
                free ^= 1u << u;
                unsigned vs = leave[u] & free;
                if (!vs)
                    continue;
                int v = first(vs);
                free ^= 1u << v;
                leave[u] ^= 1u << v;
                leave[v] ^= 1u << u;
                ++pairs;
            }
            int d = std::min(int(degree_cap[j]), n + j - 1 - pairs);
            added_after += d;
            cost_after += d / 2;
        }
        if (m + added_after - p < threshold || best + cost_after <= 2 * p)
            return false;
    }
    if (waterfill && n < N) {
        degree_envelope(deg, n, N, degree_cap, added, cost);
        target = m + added - threshold + 1;
        if (std::max(p, min_r) >= target || best + cost <= 2 * std::max(p, min_r))
            return false;
    }
    if (previous_weak || previous_strong) {
        int prior = previous_strong ? (N - 2) * (N - 2) / 4 + 1 : (N - 1) * (N - 2) / 4;
        int D = threshold - 1 - prior, t = N - n;
        int final_min =
            t ? std::max(0, threshold + std::max(p, min_r) - m - added + int(degree_cap[t])) : 0;
        Rows need{}, forced{};
        int total = 0;
        for (int i = 0; i < n; ++i) {
            int d = deg[i], required = final_min;
            if (d <= D)
                required = std::max(required, std::min(D + 1, 2 * matching(a, a[i]) + 2));
            need[i] = std::max(0, required - d);
            if (int(need[i]) > t)
                return false;
            total += need[i];
        }
        if (total > added)
            return false;
        for (int i = 0; i < n; ++i)
            for (unsigned s = leave[i]; s; s &= s - 1) {
                int j = first(s);
                if (int(need[i] + need[j]) > t)
                    forced[i] |= 1u << j;
            }
        int lower = std::max(min_r, p + matching(forced, (1u << n) - 1));
        if (lower >= target || best + cost <= 2 * lower)
            return false;
    }
    unsigned proof[160]{}, mask = 0;
    // A witness for either alternative closes every allowed extension.
    bounded = partial_budget > 0 && n < N;
    remaining_nodes = partial_budget;
    int goal = std::min({target, (best + cost + 1) / 2, max_r + 1});
    if (pack(a, n, goal, proof))
        return false;
    std::array<unsigned, 5> alternatives{};
    int cut_count = 0;
    int val = m;
    for (unsigned i = 1; i < (1u << (n - 1)); ++i) {
        int v = first(i), change = int(deg[v]) - 2 * pop(mask & a[v]);
        val += (mask >> v & 1) ? change : -change;
        mask ^= 1u << v;
        if (val < best) {
            best = val;
            bestmask = mask;
            cut_count = 0;
        } else if (enhanced && val == best && mask != bestmask && cut_count < 5)
            alternatives[cut_count++] = mask;
        if (best + cost <= 2 * std::max(p, min_r))
            return false;
    }
    int exact_goal = std::min({target, (best + cost + 1) / 2, max_r + 1});
    remaining_nodes = partial_budget;
    if (exact_goal < goal && pack(a, n, exact_goal, proof))
        return false;
    if (extension_test && p + 2 >= exact_goal &&
        excludes_saturated(a, n, N, m, deg, threshold, exact_goal - 1))
        return false;
    if (n == N && emit) {
        int r = exact_goal - 1;
        while (!pack(a, n, r, proof))
            --r;
        if (r < min_r || r > max_r)
            return false;
        assert(best > 2 * r && m - r >= threshold);
        std::string g = code(a, n);
        ++hits;
        std::printf("%s %d %d %d %d %d\n", g.c_str(), n, m, best, r,
                    (N - 1) * (N - 1) / 4 + 1 - m + r);
        if (m - r > (N - 1) * (N - 1) / 4 + 1) {
            // Recompute a cut witness even when the trial attained the optimum.
            for (unsigned s = 0; s < (1u << (n - 1)); ++s) {
                int c = m;
                for (unsigned x = s; x; x &= x - 1)
                    c -= pop(a[first(x)] & ~s);
                if (c == best) {
                    bestmask = s;
                    break;
                }
            }
            std::fprintf(stderr, "S-FAIL %s cut %u triangles", g.c_str(), bestmask);
            for (int i = 0; i < r; ++i)
                std::fprintf(stderr, " %u", proof[i]);
            std::fputc('\n', stderr);
        }
        std::fflush(stdout);
    }
    if (parent_cache && n >= cache_start(N) - 1 && n < N) {
        auto &snap = saved[n];
        snap.valid = true;
        snap.m = m;
        snap.b = best;
        snap.cut = bestmask;
        snap.r = p;
        if (enhanced) {
            snap.leave = actual_leave;
            snap.graph = a;
            snap.other_cuts = alternatives;
            snap.cut_count = cut_count;
        } else {
            snap.leave = a;
            greedy(a, n, &snap.leave);
        }
        for (int k = exact_goal - 1; k > p; --k) {
            bounded = true;
            remaining_nodes = 64;
            if (!pack(a, n, k, proof))
                continue;
            snap.r = k;
            snap.leave = a;
            for (int t = 0; t < k; ++t)
                for (unsigned b = proof[t]; b; b &= b - 1)
                    snap.leave[first(b)] ^= proof[t] ^ (1u << first(b));
            break;
        }
    }
    return true;
}
extern "C" int prune(unsigned *g, int n, int N) {
    assert(N <= 31 && n > 0);
    ++calls[n];
    if (n < 5) {
        ++survive[n];
        return 0;
    }
    Rows a{};
    unsigned mask = (1u << n) - 1;
    for (int i = 0; i < n; ++i)
        a[i] = (mask ^ (1u << i)) & ~reverse32(g[i]);
    // geng's maximum-degree construction is checked on the actual inputs.
    for (int i = 0; i < n - 1; ++i)
        assert(pop(a[n - 1]) <= pop(a[i]));
    if (!investigate(a, n, N, true))
        return 1;
    if (parent_cache && n >= cache_start(N) - 1 && n < N)
        std::copy(g, g + n, saved[n].raw.begin());
    ++survive[n];
    return 0;
}
extern "C" void discard(FILE *, unsigned *, int) {}
int main(int argc, char **argv) {
    if (const char *limit = std::getenv("A167_CACHE_FROM"))
        first_cached_child = std::atoi(limit);
    previous_strong = std::getenv("A167_PREVIOUS_STRONG") != nullptr;
    parent_cache = std::getenv("A167_PARENT_CERT") != nullptr;
    waterfill = std::getenv("A167_WATER") != nullptr;
    previous_weak = std::getenv("A167_PREVIOUS_WEAK") != nullptr;
    extension_test = std::getenv("A167_MATCH_EXTENSION") != nullptr;
    strong_fail_only = std::getenv("A167_STRONG_FAIL_ONLY") != nullptr;
    degree_average = std::getenv("A167_DEGREE_AVERAGE") != nullptr;
    if (const char *high = std::getenv("A167_MAX_R"))
        max_r = std::atoi(high);
    if (const char *low = std::getenv("A167_MIN_R"))
        min_r = std::atoi(low);
    if (const char *limit = std::getenv("A167_PARTIAL_BUDGET"))
        partial_budget = std::atoi(limit);
    weak_only = std::getenv("A167_WEAK_ONLY") != nullptr;
    enhanced = std::getenv("A167_INHERIT") != nullptr;
    int rc = generate(argc, argv);
    if (enhanced)
        std::fprintf(stderr, "multiple inherited witnesses enabled\n");
    if (parent_cache)
        std::fprintf(stderr, "parent certificates enabled\n");
    for (int n = 1; n < 32; ++n)
        if (calls[n])
            std::fprintf(stderr, "level %d %lld %lld\n", n, calls[n], survive[n]);
    std::fprintf(stderr, "hits %lld\n", hits);
    return rc;
}
