#!/usr/bin/env python3
"""Check the recorded certificates without rerunning any enumeration (standard library only).

results/tight_dense_witnesses.json lists every dense graph on 4 to 11 vertices with
tau_bip = 2 nu_3 > 0 found by the census (52 graphs). results/maximum_witnesses.json lists one
graph per order 3 to 11 with the largest tau_bip. Each record gives the graph in graph6, its edge
list, a cut side A, a triangle packing P and a triangle-hitting edge set S, with the claimed
values tau_bip, nu_3 and tau_3.

For every record this script:
  1. decodes the graph6 string itself and compares it with the edge list and m,
  2. checks the witnesses: A has exactly tau_bip monochromatic edges, P consists of nu_3
     pairwise edge-disjoint triangles of the graph, S has tau_3 edges and meets every triangle,
  3. recomputes tau_bip from the edges alone, by all 2^(k-1) cuts,
and, for the tight file, also recomputes nu_3 and tau_3 by exact searches and checks checks density, tau_bip = 2 nu_3 > 0 and the number of graphs per order
against ../expected_counts.tsv. For the maximum file it checks tau_bip = C(k,2) - floor(k^2/4),
which is an upper bound for every graph on k vertices (balanced cut) attained by K_k.

The certificates show that these graphs satisfy DBTL with equality. They say nothing about the
graphs that are not listed: that the list is complete comes from the census.
"""
import json
import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def fail(msg):
    sys.exit(f"verify_certificates: {msg}")


def decode_graph6(s):
    n = ord(s[0]) - 63
    if not 1 <= n <= 62:
        fail(f"bad graph6 {s}")
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        if not 0 <= v < 64:
            fail(f"bad graph6 {s}")
        bits += [(v >> (5 - i)) & 1 for i in range(6)]
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    if len(bits) < len(pairs) or any(bits[len(pairs):]) or len(s) != 1 + (len(pairs) + 5) // 6:
        fail(f"bad graph6 length or padding {s}")
    return n, sorted((i, j) for (i, j), b in zip(pairs, bits) if b)


def triangles(n, E):
    return [t for t in combinations(range(n), 3) if all(e in E for e in combinations(t, 2))]


def min_cut_mono(n, edges):
    best = len(edges)
    for side in range(1 << (n - 1)):
        best = min(best, sum(1 for i, j in edges if (side >> i & 1) == (side >> j & 1)))
    return best


def max_packing(tris):
    """Largest set of pairwise edge-disjoint triangles, by include/exclude search."""
    tedges = [frozenset(combinations(t, 2)) for t in tris]
    best = 0

    def rec(i, used, size):
        nonlocal best
        if size + (len(tris) - i) <= best:
            return
        if i == len(tris):
            best = max(best, size)
            return
        if not (tedges[i] & used):
            rec(i + 1, used | tedges[i], size + 1)
        rec(i + 1, used, size)

    rec(0, frozenset(), 0)
    return best


def min_cover(tris):
    """Smallest edge set meeting every triangle: branch on the edges of an unmet triangle."""
    def can(left, budget):
        if not left:
            return True
        if budget == 0:
            return False
        for e in combinations(left[0], 2):
            if can([t for t in left if not set(e) <= set(t)], budget - 1):
                return True
        return False

    b = 0
    while not can(tris, b):
        b += 1
    return b


def check_record(c, optima):
    n, edges = decode_graph6(c["graph6"])
    E = set(edges)
    if n != c["k"] or edges != sorted(map(tuple, c["edges"])) or len(E) != c["m"]:
        fail(f"{c['graph6']}: edge list or m does not match graph6")
    tris = triangles(n, E)
    A = set(c["A"])
    if not A <= set(range(n)) or sum((i in A) == (j in A) for i, j in E) != c["tau_bip"]:
        fail(f"{c['graph6']}: cut witness")
    used = [e for q in c["P"] for e in combinations(sorted(q), 2)]
    if (any(len(set(q)) != 3 for q in c["P"]) or not set(used) <= E
            or len(set(used)) != len(used) or len(c["P"]) != c["nu_3"]):
        fail(f"{c['graph6']}: packing witness")
    S = set(map(tuple, c["S"]))
    if not S <= E or len(S) != c["tau_3"] or any(not (set(combinations(t, 2)) & S) for t in tris):
        fail(f"{c['graph6']}: cover witness")
    if min_cut_mono(n, edges) != c["tau_bip"]:
        fail(f"{c['graph6']}: recomputed tau_bip differs from the record")
    if optima and (max_packing(tris), min_cover(tris)) != (c["nu_3"], c["tau_3"]):
        got = (max_packing(tris), min_cover(tris))
        fail(f"{c['graph6']}: recomputed (nu_3, tau_3) = {got} differ from the record")
    return n, len(E)


def main():
    exp = {int(r[0]): r for r in (l.split("\t") for l in (HERE / "../expected_counts.tsv").read_text().splitlines()
                                  if l[:1].isdigit())}
    tight = json.loads((HERE / "results/tight_dense_witnesses.json").read_text())
    per_k = {}
    for c in tight:
        n, m = check_record(c, True)
        if not (2 * m > n * (n - 1) // 2 and c["tau_bip"] == 2 * c["nu_3"] > 0):
            fail(f"{c['graph6']}: not a dense positive equality case")
        per_k[n] = per_k.get(n, 0) + 1
    if len({c["graph6"] for c in tight}) != len(tight):
        fail("duplicate graph in the tight file")
    for k in range(1, 12):
        if per_k.get(k, 0) != int(exp[k][4]):
            fail(f"k={k}: {per_k.get(k, 0)} tight certificates, expected {exp[k][4]}")
    print(f"tight certificates OK: {len(tight)} dense graphs with tau_bip = 2 nu_3 > 0, per order "
          + " ".join(f"{k}:{per_k[k]}" for k in sorted(per_k)))
    maxima = json.loads((HERE / "results/maximum_witnesses.json").read_text())
    for c in maxima:
        n, m = check_record(c, False)
        bound = n * (n - 1) // 2 - n * n // 4
        if c["tau_bip"] != bound or (exp[n][6] != "-" and int(exp[n][6]) != bound):
            fail(f"{c['graph6']}: maximum tau_bip")
    print(f"maximum certificates OK: orders {sorted(c['k'] for c in maxima)}, tau_bip = C(k,2) - floor(k^2/4)")


if __name__ == "__main__":
    main()
