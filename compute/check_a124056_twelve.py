#!/usr/bin/env python3
"""Finite lists for notes/14_twelve.md (12 occurs infinitely often in A124056).
Usage: python3 compute/check_a124056_twelve.py   (well under a minute)
Each list is also checked by hand in the note; the program only repeats them.
(a) Lemma Z, Step 3, for s = 4..9 with no output 12.  (b) Proposition 1''.  (c) Case B1: histories of 2q.
(d) Case A5.  (e) Lemma B and longest pair histories.  (f) The set U.  (g) Elements larger than 31.  (h) The sequence."""
from itertools import combinations, product
from functools import lru_cache
FV = 12
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
def adm(v, E): return v != FV and any(v % d == 0 for d in E)
def antichain(F): return not any(a != b and b % a == 0 for a in F for b in F)
def longest(E, smax, starts, smin=0):
    """longest history 2 + j + sigma_j, sigma nondecreasing, smin <= sigma <= smax, every output covered by E and not 12,
    the first r0 outputs consecutive from 3 + s1, for (s1, r0) in starts"""
    @lru_cache(None)
    def rec(sig, j):
        return max([j] + [rec(s2, j + 1) for s2 in range(sig, smax + 1) if adm(3 + s2 + j, E)])
    return max([0] + [rec(s1, r0) for s1, r0 in starts if smin <= s1 <= smax and all(adm(3 + s1 + j, E) for j in range(r0))])

print("(a) Lemma Z, Step 3: sequences (c_1..c_k) nondecreasing in {0,1,2}, c_k = 2, at least two entries >= 1,")
print("    every output 2 + s + j + c_j a multiple of 3 or 4 and not 12")
for s in range(4, 10):
    n = 0
    for k in range(1, 13):
        for c in product(range(3), repeat=k):
            if list(c) != sorted(c) or c[-1] != 2 or sum(1 for x in c if x >= 1) < 2: continue
            ys = [2 + s + j + c[j - 1] for j in range(1, k + 1)]
            if all((y % 3 == 0 or y % 4 == 0) and y != FV for y in ys): n += 1
    print(f"  s = {s}: {n}")

print("(b) Proposition 1''.  D = {3,4,5} + elements <= 29 + nb elements > 29 (these divide no number <= 29); 11 is infinite")
cands = [g for g in range(7, 30) if g % 3 and g % 4 and g % 5]
P1 = []
for m in range(0, 7):
    for X in combinations(cands, m):
        if not antichain(X): continue
        for nb in range(0, 7 - m):
            D = (3, 4, 5) + X; r = len(D) + nb
            slow = (7 not in D) + (11 not in D)
            if r + slow > 9: continue
            k = 3 + sum(1 for g in X if isprime(g)) if r < 9 else 9
            h = 0
            while h < 9 and adm(h + 3, D): h += 1
            hi = min(9 - slow, h)
            sig = sorted({x + y for x in range(k, 10) for y in range(r, hi + 1)
                          if all(adm(v, D) for v in range(3 + x + y, 3 + x + y + r))})
            if sig: P1.append((D, nb, r, k, sig)); print("  D =", D, " further elements > 29:", nb, " r =", r, " k =", k, " sigma:", sig)
print("  records:", len(P1), "; with the sums separated:", sum(len(x[4]) for x in P1))
print("  pairs (sigma, r) other than B1 and A5:", sorted({(x, r) for D, nb, r, k, sig in P1 if r >= 6 for x in sig}))

print("(c) Case B1: histories of 2q, outputs 3 + c_j + j, c nondecreasing in [0, 4], covered by B1 = {3,4,5,17}, not 12,")
print("    with c_j = 4 at some visit j >= 4")
B1 = (3, 4, 5, 17); n = 0
def rec2(c, j):
    global n
    for c2 in range(c, 5):
        y = 3 + c2 + j
        if not adm(y, B1): continue
        if c2 == 4 and j >= 4: n += 1; continue
        if j < 30: rec2(c2, j + 1)
rec2(0, 1)
print("  number of such histories:", n)

print("(d) Case A5 (E contains 11)")
A5 = (3, 4, 5, 7, 17)
print("  3-runs covered by A5 (not 12) starting in [9, 15]:", [y for y in range(9, 16) if all(adm(v, A5) for v in range(y, y + 3))])
print("  near pair from (11, 5), sigma <= 12: at most", longest(A5, 12, [(11, 5)]), "visits; sigma <= 11:", longest(A5, 11, [(11, 5)]))
EC = [v for v in range(13, 70) if all(v % d for d in A5 + (11,))]
for nF in (0, 1, 2, 3):
    w = max((longest(A5 + (11,) + F, 12, [(11, 5), (12, 6)]), F) for mm in range(nF + 1) for F in combinations(EC, mm) if antichain(F))
    print(f"  small pair from (11,5), (12,6), sigma <= 12, |F| <= {nF} (F < 70): at most {w[0]}, F = {w[1]}")
w = max((longest(A5 + (11,) + F, 12, [(11, 5), (12, 6)]), F) for mm in range(3) for F in combinations([e for e in EC if e not in (19, 23)], mm)
        if antichain(F) and not any(19 % f == 0 or 23 % f == 0 for f in F))
print(f"  the same, |F| <= 2, no output 19 or 23: at most {w[0]}")
print("  5-runs covered by A5 starting in [14, 120]:", [y for y in range(14, 121) if all(adm(v, A5) for v in range(y, y + 5))])

print("(e) Lemma B: values in [3+t, 53+t] not covered by {3,4,5,7,11} (12 included), against 18 - t + 8")
E0 = (3, 4, 5, 7, 11)
for t in range(8, 19):
    print(f"  t = {t}: {sum(1 for v in range(3 + t, 54 + t) if not adm(v, E0))} > {26 - t}")
ECB = [v for v in range(13, 90) if all(v % d for d in E0)]
best = (0, ())
for mm in range(5):
    for F in combinations(ECB, mm):
        if antichain(F):
            L = longest(E0 + F, 18, [(t, 1) for t in range(8, 19)], 8)
            if L > best[0]: best = (L, F)
print(f"  longest history found (F < 90, |F| <= 4, sigma in [8, 18]): {best[0]}, F = {best[1]}")

print("(f) The set U")
U = sorted({p for p in range(37, 182) if isprime(p)} | {2 * p for p in range(37, 90) if isprime(p)})
print("  U =", U)
print("  largest difference of consecutive elements:", max(b - a for a, b in zip(U, U[1:])))
SMALL = (3, 4, 5, 7, 11, 13, 17, 19, 22, 23, 26, 29, 31)
print("  elements of U divisible by an element of", SMALL, ":", [u for u in U if adm(u, SMALL)])
print("  y in [32, 180] with no element of U in [y, y+5]:", [y for y in range(32, 181) if not any(y <= u <= y + 5 for u in U)])

print("(g) Elements larger than 31")
D = (3, 4, 5, 7, 11, 19, 23)
print("  (a) not covered by", D, "in [11, 26]:", [v for v in range(11, 27) if not adm(v, D)],
      "; in [15, 40] by E = D + 17:", [v for v in range(15, 41) if not adm(v, D + (17,))],
      "; in [48, 62]:", [v for v in range(48, 63) if not adm(v, D)])
for w in (22, 11):
    for z in (26, 13):
        D = (3, 4, 5, 7, 23, w, z)
        print(f"  (b) D0 = {D}: not covered in [11, 31]: {[v for v in range(11, 32) if not adm(v, D)]};",
              f"8-windows in [50, 79] with at most one value not covered: {[(y, [v for v in range(y, y + 8) if not adm(v, D)]) for y in range(50, 80) if sum(1 for v in range(y, y + 8) if not adm(v, D)) <= 1]}")
for z in (26, 13):
    D = (3, 4, 5, 7, 11, 23, 29, z)
    print(f"  r = 9, D0 = {D}: not covered in [11, 31]: {[v for v in range(11, 32) if not adm(v, D)]};",
          f"9-windows in [57, 78] with at most one value not covered: {[y for y in range(57, 79) if sum(1 for v in range(y, y + 9) if not adm(v, D)) <= 1]}")

print("(h) The sequence itself (first 2*10^5 terms; not used in the proof)")
N = 200000
spf = list(range(N + 2))
for i in range(2, int((N + 1) ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, N + 2, i):
            if spf[j] == j: spf[j] = i
def divisors(n):
    ds = [1]
    while n > 1:
        p = spf[n]; e = 0
        while n % p == 0: n //= p; e += 1
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds
cnt = [0] * (N + 2); a = 1; seq = [1]; c2 = b2 = 0
for t in range(1, N):
    cnt[a] += 1
    b = sum(cnt[d] for d in divisors(a))
    if a % 2 == 0 and a // 2 >= 37 and spf[a // 2] == a // 2:
        c2 += 1; b2 += (b != 3 + cnt[a // 2] + cnt[a])
    a = b; seq.append(a)
print(f"  12 occurs {seq.count(12)} times; visits of 2p (p >= 37 prime) checked against 3 + C(p) + C(2p)"
      f" (counts including the current term): {c2} visits, {b2} mismatches")
