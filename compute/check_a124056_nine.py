#!/usr/bin/env python3
"""Finite checks for notes/11_nine.md (A124056, 9 finite).  Usage: python3 compute/check_a124056_nine.py
D = fast set {3,4,5} + extra; a product visited r = |D| times in a short interval has r consecutive outputs, each a multiple of an element of D, none 9."""
from itertools import combinations
TOP = 80


def ok(v, D):
    return v != 9 and any(v % d == 0 for d in D)


def extras():                                   # possible elements of D besides 3,4,5: no multiples of 3, 4, 5
    return [g for g in range(7, TOP) if g % 3 and g % 4 and g % 5]


def pairs(r):
    """all (D, sigma) with 2r <= sigma <= 12; if 7 is not in D the larger prime has at most 5 visits, so sigma <= 11"""
    res = {}
    small = [g for g in extras() if any(v % g == 0 for v in range(9, 12 + 3 + r))]     # only these can cover an output
    for k in range(0, r - 2):
        for ex in combinations(small, k):
            D = (3, 4, 5) + ex
            hi = 12 if 7 in ex or k < r - 3 else 11            # k < r-3: the rest of D covers nothing here and may contain 7
            if k < r - 3 and 7 not in ex:
                hi = 11                                        # 7 covers 14, so 7 in D is always listed in ex when 14 matters
                if all(ok(v, D) for v in range(15, 15 + r)):
                    res.setdefault((ex, "7 may be an unlisted element"), []).append(12)
            for s in range(2 * r, hi + 1):
                if all(ok(v, D) for v in range(3 + s, 3 + s + r)):
                    res.setdefault(ex, []).append(s)
    return res


for r in (3, 4, 5, 6):
    print("r =", r, "possible (extra elements: sigma):", pairs(r))


def maxpair():
    """greatest number of visits of a pair pq first visited when both primes have >= 5 visits; emitters 3,4,5,7,17 and at most one e"""
    best = {}
    for e in [None] + [g for g in extras() if g % 7 and g % 17]:
        E = (3, 4, 5, 7, 17) + ((e,) if e else ())
        m = 0
        stack = [(s, 1) for s in (10, 11, 12) if ok(3 + s, E)]
        while stack:
            s, j = stack.pop()
            m = max(m, j)
            stack += [(t, j + 1) for t in range(s, 13) if ok(3 + t + j, E)]
        best.setdefault(m, []).append(e)
    return best


print("r = 6 with sigma = 10, 11, 12, and 7 in D:", {s: [ex for ex in combinations([g for g in extras() if g < 21], 3) if 7 in ex
      and all(ok(v, (3, 4, 5) + ex) for v in range(3 + s, 9 + s))] for s in (10, 11, 12)})
mp = maxpair()
print("max number of visits of a pair: {max: e}", {m: e[:6] for m, e in mp.items()})
M = max(mp)
for r, D in ((5, (3, 4, 5, 7, 17)), (5, (3, 4, 5, 14, 17)), (6, (3, 4, 5, 7, 17, 19))):
    lo, hi = 3 + 3 * 5 + 3 * 5, 3 + 18 + 3 * M              # primes and pairs have at least 5 visits
    print("triples, D =", D, "first output between", lo, "and", hi, "possible starts:", [a for a in range(lo, hi + 1) if all(ok(v, D) for v in range(a, a + r))])
