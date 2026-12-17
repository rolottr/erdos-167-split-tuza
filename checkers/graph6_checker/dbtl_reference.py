#!/usr/bin/env python3
"""Slow brute-force reference for dbtl_check.c (n <= 7).

Reads graph6 lines on stdin; for every graph prints "g6 m tau_bip nu" with
tau_bip by enumeration of all vertex 2-colourings and nu by enumeration of
triangle subsets in increasing size (exact). Used only to cross-check the C
checker on small n. Pure standard library.
"""
import sys
from itertools import combinations


def parse_g6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits.extend((v >> (5 - i)) & 1 for i in range(6))
    edges = []
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges


def tau_bip(n, edges):
    best = len(edges)
    for mask in range(1 << n):
        mono = sum(1 for (u, v) in edges if ((mask >> u) & 1) == ((mask >> v) & 1))
        best = min(best, mono)
    return best


def nu(n, edges):
    es = set(edges)
    tris = [frozenset({(a, b), (a, c), (b, c)}) for a, b, c in combinations(range(n), 3)
            if (a, b) in es and (a, c) in es and (b, c) in es]
    best = 0

    def rec(i, used, cnt):
        nonlocal best
        if cnt > best:
            best = cnt
        if cnt + (len(tris) - i) <= best:
            return
        for j in range(i, len(tris)):
            if not (tris[j] & used):
                rec(j + 1, used | tris[j], cnt + 1)

    rec(0, frozenset(), 0)
    return best


for line in sys.stdin:
    line = line.strip()
    if not line or line.startswith('>'):
        continue
    n, edges = parse_g6(line)
    print(line, len(edges), tau_bip(n, edges), nu(n, edges))
