#!/usr/bin/env python3
"""Finite case lists for 'A124056: 10 occurs infinitely often' (notes/12_ten.md).  Usage: python3 compute/check_a124056_ten.py
(a) Lemma Z: histories of p0 q (s = 4..8 visits of p0) in which every output is a multiple of 3 or 4.
(b) Pair stage: the sets D(s) and sums sigma that pass Lemma P/K, the near-prime bound and the run condition.
(c) Triple stage: the bounds for pairs and the admissible runs in the ranges used."""
from itertools import combinations, combinations_with_replacement as cwr, product
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
def adm(v, D): return v != 10 and any(v % d == 0 for d in D)

print("(a) Lemma Z")
for s in range(4, 9):
    bad = []
    for k in range(2, 12):
        for c in cwr(range(3), k):
            if c[-1] != 2 or sum(1 for x in c if x >= 1) < 2: continue
            outs = [2 + s + c[j] + j + 1 for j in range(k)]
            if 10 in outs or any(v % 3 and v % 4 for v in outs): continue
            bad.append((c, outs))
    print(f"  s = {s}: {len(bad)} histories with all outputs multiples of 3 or 4")

print("(b) Pair stage.  D = {3,4,5} + small elements (<= 23, not multiples of 3, 4, 5) + nb elements > 23")
cands = [g for g in range(7, 24) if g % 3 and g % 4 and g % 5]
found = []
for m in range(0, 5):
    for X in combinations(cands, m):
        if any(a != b and b % a == 0 for a in X for b in X): continue
        for nb in range(0, 5 - m):
            Dsm = (3, 4, 5) + X; r = len(Dsm) + nb
            if r > 7: continue
            slow_min = 0 if 7 in Dsm else 1           # 7 is an emitter; if it is not in D it is slow
            if r + slow_min > 7: continue             # Lemma K
            # emitters in D: 3, 4, 5, prime elements; composite elements count only if r = 7 (no slow emitter left)
            k = 3 + sum(1 for g in X if isprime(g) or r == 7) + (nb if r == 7 else 0)
            cm = 0
            while cm < 7 and adm(cm + 3, Dsm): cm += 1          # near prime: outputs 3..c+2 admissible
            near_hi = min(7 - slow_min, cm)
            if near_hi < r: continue
            sig = sorted({x + y for x in range(k, 8) for y in range(r, near_hi + 1)
                          if all(adm(v, Dsm) for v in range(3 + x + y, 3 + x + y + r))})
            if sig: found.append((Dsm, nb, k, sig))
for f in found: print("  D small part =", f[0], " big elements:", f[1], " k =", f[2], " sigma:", f[3])

print("(c) Triple stage")
A5 = (3, 4, 5, 7, 17); A6 = (3, 4, 5, 7, 17, 19)
def runs(D, lo, hi): return [y for y in range(lo, hi + 1) if all(adm(v, D) for v in range(y, y + len(D)))]
print("  5-runs admissible for A5 with start in [33, 47]:", runs(A5, 33, 47), "  (first ones above 14:", runs(A5, 15, 60), ")")
print("  6-runs admissible for A6 with start in [39, 120]:", runs(A6, 39, 120))
def longest(E, S, starts, first):
    best = 0
    def rec(sig, j):
        nonlocal best; best = max(best, j)
        for s2 in range(sig, S + 1):
            if adm(3 + s2 + j, E): rec(s2, j + 1)
    for s1 in starts:
        if s1 <= S and all(adm(3 + s1 + j, E) for j in range(first)): rec(s1, first)
    return best
print("  near pair in case A5 (outputs admissible for A5, sigma_1 >= 10, sigma <= 12):", longest(A5, 12, [10, 11, 12], 0))
EC = [v for v in range(11, 201) if all(v % d for d in A5)]
worst = max((longest(A5 + F, 12, [11], 5), F) for m in range(3) for F in combinations(EC, m))
worst2 = max((longest(A5 + F, 12, [12], 6), F) for m in range(3) for F in combinations(EC, m))
print("  tiny pair in case A5, start sigma = 11 (5 consecutive), sigma <= 12, |F| <= 2, F <= 200: max", worst)
print("  tiny pair in case A5, start sigma = 12 (6 consecutive), sigma <= 12, |F| <= 2, F <= 200: max", worst2)
EC6 = [v for v in range(11, 201) if all(v % d for d in A6)]
worst6 = max((longest(A6 + F, 14, [10, 11, 12, 13, 14], 0), F) for m in range(2) for F in combinations(EC6, m))
print("  any pair in case A6 (sigma_1 >= 10, sigma <= 14, E = A6 + at most one more, <= 200): max", worst6,
      " so y <= 3 + 21 + 3 * max =", 24 + 3 * worst6[0])
