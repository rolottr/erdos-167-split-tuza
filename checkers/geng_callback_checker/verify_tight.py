"""Recompute the two optima on positive equality witnesses from check.c."""
from functools import cache
from itertools import combinations
from pathlib import Path
import re
import sys


def optima(n, mask):
    pairs = [(i, j) for j in range(n) for i in reversed(range(j))]
    edges = [e for i, e in enumerate(pairs) if mask & (1 << i)]
    cut_cost = min(sum((side >> u ^ side >> v) & 1 == 0 for u, v in edges)
                   for side in range(1 << n))
    triangles = [set(t) for t in combinations(range(n), 3)
                 if all(e in edges for e in combinations(t, 2))]
    # Packing is maximum independent set in the triangle conflict graph.
    conflicts = [sum(1 << j for j, other in enumerate(triangles)
                     if len(t & other) >= 2) for t in triangles]

    @cache
    def packing(options):
        if not options:
            return 0
        pivot = max((i for i in range(len(triangles)) if options >> i & 1),
                    key=lambda i: (conflicts[i] & options).bit_count())
        return max(1 + packing(options & ~conflicts[pivot]),
                   packing(options ^ (1 << pivot)))

    return cut_cost, packing((1 << len(triangles)) - 1)


if __name__ == "__main__":
    for line in Path(sys.argv[1]).read_text().splitlines():
        match = re.fullmatch(r"tight n=(\d+) edges=([0-9a-f]+) tau=(\d+)", line)
        if match:
            n, mask, reported = match.groups()
            b, p = optima(int(n), int(mask, 16))
            print(f"{mask} b={b} p={p}")
            assert b == int(reported) == 2*p and b > 0
