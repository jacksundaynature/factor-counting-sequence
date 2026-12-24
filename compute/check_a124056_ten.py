#!/usr/bin/env python3
"""Finite case lists for 'A124056: 10 occurs infinitely often' (notes/12_ten.md).  Usage: python3 compute/check_a124056_ten.py
(a) Lemma Z: histories of p0 q (s = 4..8 visits of p0) in which every output is a multiple of 3 or 4.
(b) Pair stage: the sets D(s) and sums sigma that pass Lemma R, the near-prime bound and the run condition.
(c) Triple stage (section 4): the bounds for pairs and the admissible runs in the ranges used."""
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
            # emitters in D: 3, 4, 5, prime elements; composite elements count only if r = 7 (then all are emitters)
            k = 3 + sum(1 for g in X if isprime(g) or r == 7) + (nb if r == 7 else 0)
            cm = 0
            while cm < 7 and adm(cm + 3, Dsm): cm += 1          # near prime: outputs 3..c+2 admissible
            near_hi = cm                             # at most 4 if 7 is not in D
            if near_hi < r: continue
            sig = sorted({x + y for x in range(k, 8) for y in range(r, near_hi + 1)
                          if all(adm(v, Dsm) for v in range(3 + x + y, 3 + x + y + r))})
            if sig: found.append((Dsm, nb, k, sig))
for f in found: print("  D small part =", f[0], " big elements:", f[1], " k =", f[2], " sigma:", f[3])

print("(c) Triple stage")
from math import gcd
A5 = (3, 4, 5, 7, 17); A6 = (3, 4, 5, 7, 17, 19)
def runs(D, lo, hi): return [y for y in range(lo, hi + 1) if all(adm(v, D) for v in range(y, y + len(D)))]
def unc(D, lo, hi): return [v for v in range(lo, hi + 1) if not adm(v, D)]
def indep(W, D): return all(not adm(w, D) for w in W) and all(gcd(a, b) <= 2 for a, b in combinations(W, 2))
W6 = (22, 23, 26, 29, 31, 37); W5 = (19, 22, 23, 26)
print("  A6: no element of", W6, "is a multiple of an element of A6, and no integer >= 3 divides two of them:", indep(W6, A6))
print("  A6, pairs: 21 outputs would lie in [13, 37]:", 37 - 13 + 1, "integers, at least", len(W6) - 1, "excluded")
print("  A6: 6-runs with start in [33, 84]:", runs(A6, 33, 84))
print("  A5, Step 1: 5-runs with start in [13, 17]:", [y for y in runs(A5, 13, 17)])
print("  A5, Step 2: excluded in [13, 22]:", unc(A5, 13, 22), "so at most", 10 - len(unc(A5, 13, 22)), "visits")
print("  A5, Step 3: 13 is excluded for A6:", not adm(13, A6), "; independent:", W5, indep(W5, A5),
      "; 13 outputs would lie in [14, 27]:", 27 - 14 + 1, "integers, at least", len(W5) - 2, "excluded")
def longest(E, S, starts):
    best = 0
    def rec(sig, j):
        nonlocal best; best = max(best, j)
        for s2 in range(sig, S + 1):
            if adm(3 + s2 + j, E): rec(s2, j + 1)
    for s1 in starts:
        if adm(3 + s1, E): rec(s1, 1)
    return best
EC = [v for v in range(11, 60) if not adm(v, A5) and v != 10]
print("  A5, Step 3, enumeration: 11 <= sigma <= 12, at most two further emitters below 60: at most",
      max(longest(A5 + F, 12, [11, 12]) for m in range(3) for F in combinations(EC, m)), "visits")
print("  A5, Step 4: 5-runs with start in [33, 47]:", runs(A5, 33, 47), " (starts in [20, 60]:", runs(A5, 20, 60), ")")
