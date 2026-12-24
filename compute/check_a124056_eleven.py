#!/usr/bin/env python3
"""Finite lists for notes/13_eleven.md (11 occurs infinitely often in A124056).
Usage: python3 compute/check_a124056_eleven.py   (a few seconds)
Each list is also checked by hand in the note; the program only repeats them.
(a) Lemma Z, Step 3 of note 12, for s = 4..8: sequences without an output that is not a multiple of 3 or 4.
(b) Proposition 1': the sets D(s) and sums sigma.
(c) Lemma B: the bound for pairs, and the longest pair histories found by search.
(d) Case A5.  (e) Case B1.  (f) The runs in section 4.3."""
from itertools import combinations, product
FV = 11
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
def adm(v, E): return v != FV and any(v % d == 0 for d in E)
def antichain(F): return not any(a != b and b % a == 0 for a in F for b in F)

print("(a) Lemma Z, Step 3: number of sequences (c_1..c_k) nondecreasing in {0,1,2}, c_k = 2, at least two entries >= 1,")
print("    with every output 2 + s + j + c_j a multiple of 3 or 4")
for s in range(4, 9):
    n = 0
    for k in range(1, 12):
        for c in product(range(3), repeat=k):
            if list(c) != sorted(c) or c[-1] != 2 or sum(1 for x in c if x >= 1) < 2: continue
            if all((2 + s + j + c[j - 1]) % 3 == 0 or (2 + s + j + c[j - 1]) % 4 == 0 for j in range(1, k + 1)): n += 1
    print(f"  s = {s}: {n}")

print("(b) Proposition 1'.  D = {3,4,5} + elements <= 26 + nb elements > 26 (these divide no number <= 26)")
cands = [g for g in range(7, 27) if g % 3 and g % 4 and g % 5 and g != FV]
def emitter_small(g, r):
    # prime, or 22 (its only proper divisor >= 3 is 11, which is finite), or every element when r = 8 (no slow emitter)
    return isprime(g) or all(d == FV for d in range(3, g) if g % d == 0) or r == 8
for m in range(0, 6):
    for X in combinations(cands, m):
        if not antichain(X): continue
        for nb in range(0, 6 - m):
            D = (3, 4, 5) + X; r = len(D) + nb
            slow_min = 0 if 7 in D else 1
            if r + slow_min > 8: continue
            k = 3 + sum(1 for g in X if emitter_small(g, r)) + (nb if r == 8 else 0)
            h = 4 if 7 not in D else 8 - slow_min
            sig = sorted({x + y for x in range(k, 9) for y in range(r, h + 1)
                          if all(adm(v, D) for v in range(3 + x + y, 3 + x + y + r))})
            if sig: print("  D =", D, " further elements > 26:", nb, " k =", k, " sigma:", sig)

print("(c) Pairs.  Lemma B: #(values in [3+t, 2+t+m] that are not multiples of elements of D) <= 16 - t + 2|F|")
def lemmaB(D, nF):
    best = 0
    for t in range(6, 17):
        m = 0
        while sum(1 for v in range(3 + t, m + 3 + t) if not adm(v, D)) <= 16 - t + 2 * nF: m += 1
        best = max(best, m - 1)
    return best
def longest(E, smin, smax=16):
    reach = [s for s in range(smin, smax + 1) if adm(3 + s, E)]; j = 0
    while reach:
        j += 1; lo = min(reach); reach = [s for s in range(lo, smax + 1) if adm(3 + s + j, E)]
    return j
CASES = [("A6", (3, 4, 5, 7, 17, 19), 2), ("G7", (3, 4, 5, 7, 19, 22, 23), 1),
         ("G8", (3, 4, 5, 7, 13, 19, 22, 23), 0), ("G8'", (3, 4, 5, 7, 19, 22, 23, 26), 0)]
for name, D, nF in CASES:
    EC = [v for v in range(13, 301) if not any(v % d == 0 for d in D) and v != FV]
    dp = max((longest(D + F, 6), F) for m in range(nF + 1) for F in combinations(EC, m) if antichain(F))
    print(f"  {name}: Lemma B gives m <= {lemmaB(D, nF)};  longest history found (F <= 300, |F| <= {nF}): {dp[0]}, F = {dp[1]}")

def longest_start(E, S, starts):
    best = 0
    def rec(sig, j):
        nonlocal best; best = max(best, j)
        for s2 in range(sig, S + 1):
            if adm(3 + s2 + j, E): rec(s2, j + 1)
    for s1, r0 in starts:
        if all(adm(3 + s1 + j, E) for j in range(r0)): rec(s1, r0)
    return best

print("(d) Case A5")
A5 = (3, 4, 5, 7, 17)
print("  3-runs admissible for A5 starting in [9, 15]:", [y for y in range(9, 16) if all(adm(v, A5) for v in range(y, y + 3))])
print("  near pair from (sigma', r) = (11, 5), sigma <= 12: at most", longest_start(A5, 12, [(11, 5)]),
      "visits; sigma <= 11: at most", longest_start(A5, 11, [(11, 5)]))
EC5 = [v for v in range(13, 61) if all(v % d for d in A5) and v != FV]
for nF in (2, 3):
    w = max((longest_start(A5 + F, 12, [(11, 5), (12, 4), (12, 6)]), F) for m in range(nF + 1) for F in combinations(EC5, m) if antichain(F))
    print(f"  small pair from (11,5), (12,4), (12,6), sigma <= 12, |F| <= {nF} (F <= 60): at most {w[0]}, F = {w[1]}")
print("  5-runs admissible for A5 starting in [14, 120]:", [y for y in range(14, 121) if all(adm(v, A5) for v in range(y, y + 5))])

print("(e) Case B1")
B1 = (3, 4, 5, 17); E0 = (3, 4, 5, 7, 17)
print("  3-runs admissible for B1 starting in [9, 15]:", [y for y in range(9, 16) if all(adm(v, B1) for v in range(y, y + 3))])
ECB = [v for v in range(13, 61) if all(v % d for d in E0) and v != FV]
starts = [(12, 4), (12, 6), (13, 6), (15, 7), (16, 7), (16, 8)]
w = max((longest_start(E0 + F, 16, starts), F) for m in range(4) for F in combinations(ECB, m) if antichain(F))
print(f"  small pair from {starts}, sigma <= 16, E = {{3,4,5,7,17}} + F, |F| <= 3 (F <= 60): at most {w[0]}, F = {w[1]}")
w = max((longest_start(E0 + F, 16, [(11, 5)]), F) for m in range(4) for F in combinations(ECB, m) if antichain(F))
print(f"  (for comparison, from (11, 5): at most {w[0]}, F = {w[1]})")
print("  4-runs admissible for B1 starting in [20, 120]:", [y for y in range(20, 121) if all(adm(v, B1) for v in range(y, y + 4))])

print("(f) Runs for three primes")
U = sorted({p for p in range(37, 200) if isprime(p)} | {2 * p for p in range(29, 100) if isprime(p)} | {121})
U = [u for u in U if u <= 186]
print("  U =", U)
print("  largest difference of consecutive elements of U:", max(b - a for a, b in zip(U, U[1:])))
for name, D, _ in CASES:
    r = len(D)
    print(f"  {name}: elements of U that are multiples of elements of D: {[u for u in U if adm(u, D)]};",
          f"{r}-runs starting in [39, 177]: {[y for y in range(39, 178) if all(adm(v, D) for v in range(y, y + r))]};",
          f"starts in [9, 300]: {[y for y in range(9, 301) if all(adm(v, D) for v in range(y, y + r))][:4]} ...")

print("(g) The sequence itself (first 2*10^5 terms; not used in the proof)")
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
cnt = [0] * (N + 2); a = 1; seq = [1]; checked = 0; bad = 0
for t in range(1, N):
    cnt[a] += 1
    b = sum(cnt[d] for d in divisors(a))
    if spf[a] >= 37 and spf[a] < a and a // spf[a] != spf[a] and spf[a // spf[a]] == a // spf[a]:
        p = spf[a]; q = a // p; checked += 1
        if b != 2 + cnt[p] + cnt[q] + cnt[a]: bad += 1
    a = b; seq.append(a)
print(f"  11 occurs {seq.count(11)} times; outputs of products pq of primes 37 <= p < q checked against 2 + C(p) + C(q) + C(pq)"
      f" (counts including the current term): {checked} visits, {bad} mismatches")
