#!/usr/bin/env python3
"""Checks for notes/09_seven_eight.md (A124056: the values 7 and 8). Standard library only.
Usage: python3 compute/check_a124056.py [N]   (N = number of terms, default 10**6)
1. output formula for primes p, 2q and pq; 2. the finite case lists used in the proofs; 3. counts and the inequalities of Lemma 1."""
import sys
from itertools import product


def smallest_factors(n):
    s = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if s[i] == i:
            for j in range(i * i, n + 1, i):
                if s[j] == j:
                    s[j] = i
    return s


def run(N):
    M = N + 2
    spf = smallest_factors(M)
    pi = [0] * (M + 1)
    for i in range(2, M + 1):
        pi[i] = pi[i - 1] + (spf[i] == i)
    C = [0] * (M + 1)
    x, worst = 1, [0, 0]
    tested = [0, 0, 0]
    for t in range(1, N + 1):                 # x = a(t); C counts positions < t
        ds, y = [1], x
        fac = []
        while y > 1:
            p, e = spf[y], 0
            while y % p == 0:
                y //= p
                e += 1
            fac.append((p, e))
            ds = [d * p ** k for d in ds for k in range(e + 1)]
        nxt = 1 + sum(C[d] for d in ds)       # the visit t itself is counted
        if x >= 3:
            if fac == [(x, 1)]:
                assert nxt == 3 + C[x]; tested[0] += 1
            elif len(fac) == 2 and fac[0][1] == fac[1][1] == 1:
                p, q = fac[0][0], fac[1][0]
                if p == 2:
                    assert nxt == 4 + C[q] + C[x]; tested[1] += 1
                else:
                    assert nxt == 3 + C[p] + C[q] + C[x]; tested[2] += 1
        C[x] += 1
        U, V, Z = C[3], C[4], C[5]
        worst[0] = max(worst[0], pi[U // 2] - 2 * V - Z)
        worst[1] = max(worst[1], pi[min(U, Z)] - V)
        if t in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6) or t == N:
            print("N =", t, "counts of 1..13:", C[1:14])
        x = nxt
    print("formula tested for p, 2q, pq:", tested)
    print("max over N of pi(U/2) - 2V - Z and of pi(min(U,Z)) - V:", worst)


def cases():
    # j-th visit of 2q outputs 3 + c_j + j.  8 is excluded; c_j <= 2; the k-th visit (k >= 2) has c_k = 2.
    ok = True
    for k in range(2, 12):
        for c in product(range(3), repeat=k):
            if c[-1] == 2 and all(c[i] <= c[i + 1] for i in range(k - 1)):
                out = [3 + x + j for j, x in enumerate(c, 1)]
                if 8 not in out and not ({5, 7} & set(out)):
                    ok = False
        if k > 8:
            break
    print("2q with two deliveries, 8 excluded: always an output 5 or 7:", ok)
    for name, forb in (("8, 13, 17 finite", {8, 13, 17}), ("8, 11, 17 finite", {8, 11, 17})):
        print(name, "| sigma with three allowed outputs:", {s: [3 + s, 4 + s, 5 + s] for s in range(6, 11) if not forb & {3 + s, 4 + s, 5 + s}})


cases()
run(int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6)
