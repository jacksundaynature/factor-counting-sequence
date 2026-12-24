> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns `notes/09_seven_eight.md`. The line numbers are those of the version that the referee read, then named `01_seven_eight.md`, not of the published text. After the report its two recommendations on wording were followed (the row for the value 4 in the table of §2, and "the rightmost expression in (1)" in §1), and the status texts and references were updated; the proofs are unchanged. "Note 19" and "note 20" are in the repository https://github.com/jacksundaynature/a384336-lagged-divisor-counting (`notes/19_seven_infinite_reading.md`, `notes/20_eight_eleven_thirteen.md`); the referee read them as they were on 2026-12-24 before Corollary 3 was added to note 20. Theorem 4 of the report is that Corollary 3. The method comes from a pull request (lefttosolve2/open-math-agents#281431, by @Valdemar1703) that names the same family of models for its own proof, so the referee may not be independent of the source of the method. References to internal files are replaced by short descriptions; a remark about the computing environment is removed; the mathematics and the verdicts are unchanged. The referee's programs `independent_check.cpp` and `local_checks.py` are not included; `check_a124056.py` is `compute/check_a124056.py`.

All four requested items are **PROVED**. I found no substantive gap in the supplied note. The transfer table is complete when read together with §1; two wording clarifications are noted below.

References such as “lines 54–56” refer to `01_seven_eight.md`. References to notes 19 and 20 use their public versions.

| Item | Verdict |
|---|---|
| Theorem 1: 7 occurs infinitely often in A124056 | **PROVED** |
| Transfer of Lemma 2′ and Proposition C | **PROVED** |
| Lemma 3: unconditional \(V_N\ge U_N^{1-o(1)}\) | **PROVED** |
| Lemma 5 and the five-delivery conclusions | **PROVED** |
| Lemma 6 | **PROVED** |
| Short interval, choice of \(\beta\), and both final cases | **PROVED** |
| Theorem 2: 8 occurs infinitely often in A124056 | **PROVED** |
| Theorem 4 for A384336 | **PROVED** |

These are paper-proof verdicts. I use the previously established infinitude of 3, 4 and 5 and the stated Chebyshev estimate. I did not compile Lean.

**1. Theorem 1 and the transfer from notes 19 and 20 — PROVED**

At a visit \(t\) of \(x\ge3\), the defining recurrence for A124056 gives
\[
a(t+1)=1+\sum_{d\mid x}C_{t-1}(d).
\]
Since the eventual counts of 1 and 2 are respectively 2 and 1, this becomes
\[
a(t+1)=3+[2\mid x]
       +\sum_{\substack{d\mid x\\d\ge3}}C_{t-1}(d).
\]
For A384336 the corresponding expression is
\[
3+2[2\mid x]
+\sum_{\substack{d\mid x\\d\ge3}}C_{t-1}(d).
\]
Thus the rules have the same constants for odd inputs, and differ by one for even inputs, as claimed at lines 22–26.

In particular:

| Source or quantity | A384336 | A124056 |
|---|---:|---:|
| Output at the \(j\)-th visit of an odd prime | \(j+2\) | \(j+2\) |
| Output at the \(j\)-th visit of 4 | \(j+4\) | \(j+3\) |
| Output at a visit of distinct odd-prime product \(pq\) | \(3+C(p)+C(q)+C(pq)\) | Same |
| \(P_N(8)\) | \(5+V_N\) | \(3+V_N\) |
| \(P_N(10)\) | \(5+Z_N\) | \(3+Z_N\) |
| \(P_N(11)\) | \(3\) | \(2\) |
| Output at a visit of 14 | \(5+C(7)+C(14)\) | \(4+C(7)+C(14)\) |

Counts in output formulas are taken immediately before the visit.

The inversion lemma needs special attention because of the extra current-term contribution. Its required output bound nevertheless remains unchanged. If \(a(t)=v\) and \(t\le N-1\), then
\[
a(t+1)=1+F_{t-1}(v)\le F_N(v),
\]
because the visit at \(t\) itself contributes one to \(F_N(v)\). Consequently the original intersection-counting proof still gives
\[
\pi(y)\le C_N(r+3)+P_N(v)+4.
\]
There is no missing extra \(1\) on the right.

The delivery property also survives. For \(d=3,4,5\), the visit delivering \(y\ge5\) has index \(y-2,y-3,y-2\), respectively. When \(C_N(d)\ge y\), that visit precedes the last available visit, so the delivered value occurs by position \(N\).

I checked the remaining stages of note 19 against these rules:

- Its Lemma 3 uses unchanged odd-prime-product outputs. Replacing \(P_N(8)=5+V\) by \(3+V\) only strengthens the inversion bound.
- Its Lemma 4 uses unchanged odd-prime-product outputs and the same exclusion of large-prime outputs from sources other than 3, 4 and 5. The bound involving 10 changes only by a constant.
- Its Lemma 5 again uses unchanged odd-prime-product outputs. The changed constants in \(P_N(10)\) and \(P_N(11)\) strengthen its estimates.
- The three-interval argument proving that 11 is infinite uses only the unchanged prime and odd-prime-product rules.
- In the final contradiction, finiteness of 7 makes the output of 14 eventually increase by exactly one per visit in both sequences. The different additive constant does not affect the argument.

Therefore the proof that 7 is infinite transfers.

The table at lines 36–44 is sufficient **together with line 28**, which already records the changed rule for 4. For editorial completeness, I recommend adding that rule as a table row. Also, at line 24, “the same formula” should read “the rightmost expression in (1)”: A384336 does not satisfy the first equality \(a(t+1)=1+\sum C_{t-1}(d)\).

Neither clarification affects the proof.

The assertion about Lemma 2′ and Proposition C at line 48 is also correct. The inversion argument gives, by induction, for every fixed \(v\ge3\),
\[
C_N(v)\le U_N^{1+o(1)}.
\]
Under finiteness of 8, sufficiently large primes have at most five visits. The first-visit bound for \(pq\), the three-output list
\[
3+\sigma,\quad4+\sigma,\quad5+\sigma
\]
and the charging argument of Proposition C are unchanged. Table 1 remains a layout for \(\alpha=1\). Thus finiteness of 8, 11 and 13 is incompatible with both
\[
V_N\ge U_N^{1-o(1)},\qquad Z_N\ge U_N^{1-o(1)}.
\]

**2. Lemma 3, lines 54–56 — PROVED**

Fix \(N\), and consider primes \(5\le q\le U_N/2\).

If \(C_N(q)\ge2\), the second visit of \(q\) outputs 4. Counting these distinct sources gives at most \(V_N+1\) such primes.

If \(C_N(q)\le1\), source 3 has delivered \(2q\) by \(N\). At the first visit of \(2q\), the prior count of \(q\) is either 0 or 1, so the output is
\[
4+C(q)\in\{4,5\}.
\]
Different primes give different sources \(2q\). Hence this class has size at most \(V_N+Z_N+1\). The note’s slightly looser bound is valid, and
\[
\pi(U_N/2)\le2V_N+Z_N+O(1).
\]

The transferred inversion lemma with \(r=1,v=5\), using \(P_N(5)=2\), gives
\[
\pi(\min(Z_N,U_N))\le V_N+6.
\]
If \(Z_N\ge U_N\), this immediately proves the result. Otherwise Chebyshev inversion gives
\[
Z_N\le V_N^{1+o(1)},
\]
and substitution into the preceding counting inequality again yields
\[
V_N\ge U_N^{1-o(1)}.
\]

The possible output at position \(N+1\) is covered by the additive counting constants. No finiteness hypothesis is used.

**3. Lemma 5 and Theorem 2 — PROVED**

The case analysis at lines 66–72 is correct.

Put \(M=\min(U_N,V_N)\). For a sufficiently large prime \(q\le M/2\) with \(C_N(q)\le2\), both 3 and 4 have delivered \(q\) and \(2q\) by \(N\). Each delivers \(q\) before delivering \(2q\). Consequently, at the later of their two deliveries of \(2q\), say its \(k\)-th visit,
\[
k\ge2,\qquad c_k=2.
\]
All earlier \(c_j\) lie in \(\{0,1,2\}\) and are nondecreasing.

Choose \(q\) large enough that no visit of \(2q\) outputs 8. If none of its first \(k\) visits outputs 5 or 7 either, then
\[
c_j+j\notin\{2,4,5\}.
\]
At \(j=1\), this excludes \(c_1=1\). If \(c_1=2\), monotonicity forces \(c_2=2\), producing the excluded sum 4. Thus \(c_1=0\).

At \(j=2\), the only permitted choice is \(c_2=1\). Since \(c_k=2\), this forces \(k\ge3\). But then \(c_3\in\{1,2\}\), giving the excluded sum 4 or 5. This proves the claimed output of 5 or 7.

Together with third visits of primes, this gives
\[
\pi(M/2)\le2Z_N+C_N(7)+O(1).
\]
The inversion lemma with \(r=2,v=7\) gives
\[
\pi(\min(C_N(7),M))\le Z_N+6.
\]
The same two-case inversion used in Lemma 3 proves
\[
Z_N\ge M^{1-o(1)}\ge U_N^{1-o(1)}.
\]

The subsequent conclusions at lines 74–77 are valid. Under finiteness of 8, Proposition C now forces at least one of 11 and 13 to be infinite. Together with 3, 4, 5 and 7, this supplies five distinct deliveries of every sufficiently large prime. The five-visit cap therefore implies:

- Every visit of a sufficiently large prime is one of these five deliveries.
- Exactly one of 11 and 13 is infinite.
- 17 is finite.

The assertion that no other source outputs a sufficiently large prime holds globally: the five guaranteed deliveries already exhaust that prime’s total visit allowance, regardless of their chronological order.

Lemma 6, lines 79–81, is also correct. Writing \(D=C_N(14)\) and
\[
G=4+C_N(7)+D,
\]
the distinct outputs from visits of 14 before position \(N\) avoid every prime at least \(B\). Therefore
\[
D-1\le G-\pi(G)+B,
\]
so
\[
\pi(G)\le C_N(7)+B+5.
\]
Chebyshev inversion yields
\[
C_N(14)\le C_N(7)^{1+o(1)}.
\]

The short-interval argument at lines 85–109 has the following valid details.

First, the estimates are uniform over the chosen \(x\) and \(\beta\). For example, an eventual estimate
\[
C_N(v)\le U_N^{1+\delta}
\]
becomes the stated bound \(C_n(v)\le T^{x+\varepsilon}\), uniformly for \(1\le x\le2\), by choosing \(\delta\) sufficiently small. There are only finitely many fixed values \(v\) involved.

Prime-class sizes are also uniform over the bounded range of \(b\). Chebyshev’s lower bound and the trivial upper bound give
\[
\pi(T^b)-\pi(T^{b-\varepsilon})
\ge \frac{cT^b}{b\log T}-T^{b-\varepsilon}
\ge T^{b-2\varepsilon}
\]
for all sufficiently large \(T\), uniformly in that range. No prime number theorem is needed.

Second, the steady interval exists. The total increments of \(\phi_7\) and \(\phi_e\) over \([1,2]\) are at most
\[
4+2\varepsilon<5.
\]
Among 200 intervals, one therefore has their combined increment below \(5h\), and each individual increment is at most \(5h\).

Third, condition (3) gives both absence of visits and uniformity of the count within each prime class. For each \(d\in\{7,e\}\), disjointness of the two exponent intervals means either:

- the whole class has already been delivered by \(d\) by \(n\); or
- no member of the class has been delivered by \(d\) by \(n'\).

The \(\varepsilon\) enlargement absorbs the additive \(2\) in the delivery outputs. With the three earlier deliveries, every prime in the class consequently has the same count, fixed throughout the interval.

Fourth, the excluded lengths for \(\beta\) are correct. Each class-source combination excludes an interval of length at most
\[
5h+2\varepsilon.
\]
Thus all four exclusions have total length at most
\[
4(5h+2\varepsilon)=0.1004<0.11<0.2.
\]
A permissible \(\beta\in[0.2,0.4]\) exists. Both prime classes lie within the stated admissible range and are disjoint.

Finally, there are at least \(T^{s-4\varepsilon}\) candidate products, whereas
\[
|A(n)|\le T^{x+2\varepsilon},\qquad
s-4\varepsilon=x+46\varepsilon.
\]
After removing \(A(n)\), at least \(T^{s-5\varepsilon}\) remain for large \(T\). They receive three deliveries by \(n'\), and their prime-factor counts remain fixed, giving exactly the displayed three-output list.

For **\(e=11\)**, finiteness of 13 restricts the possible sums to
\[
\sigma\in\{6,7\}.
\]
Each corresponding list contains 11. Hence
\[
\phi_{11}(x')\ge s-6\varepsilon,
\]
and steadiness gives
\[
\phi_{11}(x)\ge s-6\varepsilon-5h>s-0.1>b_2.
\]
Thus 11 has already delivered both prime classes by \(n\), forcing both factor counts to be at least four and \(\sigma\ge8\), a contradiction.

For **\(e=13\)**, finiteness of 11 restricts the sums to
\[
\sigma\in\{9,10\}.
\]
Both lists contain 13 and 14. The resulting lower bounds, together with Lemma 6, give
\[
\phi_{13}(x'),\phi_7(x')\ge s-6\varepsilon.
\]
There is sufficient slack here: the lower bound for \(C_{n'}(14)\) has exponent \(s-5\varepsilon\), and the \(o(1)\) loss in Lemma 6 can be absorbed within the additional \(\varepsilon\), uniformly for \(s\in[1,2]\).

Steadiness then gives
\[
\phi_{13}(x),\phi_7(x)
\ge s-6\varepsilon-5h>s-0.1.
\]

The last step at line 109 is valid. Take
\[
p\in\mathcal P(0.3),\qquad
q\in\mathcal P(s-0.3-8\varepsilon).
\]
Both class exponents are below \(s-0.1\), and below \(x-\varepsilon\). Therefore all five sources have delivered both primes by \(n\). Their counts are exactly five thereafter.

There are at least
\[
T^{s-12\varepsilon}=T^{x+38\varepsilon}
\]
such products, exceeding \(|A(n)|\). Choose one outside \(A(n)\). Its size satisfies
\[
pq\le T^{s-8\varepsilon}
<T^{s-6\varepsilon}
\le \min(C_{n'}(7),C_{n'}(13)).
\]
Sources 3, 4 and 5 also have counts exceeding \(pq\) at \(n'\). Thus all five sources deliver this product by \(n'\), and its first five visits occur in \((n,n']\).

Since both factor counts are already five, these visits output
\[
13,\ 14,\ 15,\ 16,\ 17.
\]
The product tends uniformly to infinity with \(T\), so finiteness of 17 excludes this output for sufficiently large \(T\). The contradiction proves Theorem 2.

**4. Theorem 4 for A384336, lines 115–117 — PROVED**

Assume that 8 is finite. Note 19 supplies infinitely many visits of 7, so every sufficiently large prime has the four deliveries by 3, 4, 5 and 7. The sixth-visit output of a prime is 8, so such primes have at most five visits.

There are two exhaustive cases:

- If 11 or 13 is infinite, it supplies a fifth distinct delivery of every sufficiently large prime. Every such prime therefore has exactly five visits.
- If both are finite, hypothesis H of note 20 holds. Theorem H excludes every prime with exactly four visits. Combined with the four-to-five visit bound, this again gives exactly five visits for every sufficiently large prime.

This proves the stated conclusion directly. There is no circular dependence: note 19 does not depend on note 20, and Theorem H uses only the elementary facts, inversion bounds and Proposition C.

**5. Numerical verification**

These computations support the finite checks only; they are not used as proofs of recurrence.

I wrote `independent_check.cpp` from the defining recurrence before reading the supplied checker. It generates the sequence by summing prior occurrence counts over divisors, including the current term. Its first 1,000 terms were also compared with a direct scan of all preceding terms, with no discrepancy.

For the first \(10^6\) terms, the independent computation reproduced every entry of the supplied table:

| \(N\) | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(10^4\) | 149 | 128 | 106 | 109 | 99 | 93 | 98 | 95 | 86 | 81 | 79 |
| \(10^5\) | 688 | 578 | 538 | 519 | 476 | 448 | 433 | 424 | 404 | 395 | 366 |
| \(10^6\) | 3441 | 2912 | 2669 | 2529 | 2382 | 2261 | 2206 | 2117 | 2030 | 1964 | 1913 |

Specialized output checks passed at all applicable visits through position \(10^6\):

| Source type | Visits checked |
|---|---:|
| Odd prime | 146,832 |
| 4 | 2,912 |
| Twice an odd prime | 79,648 |
| Product of distinct odd primes | 187,737 |

The independent `local_checks.py` also verified:

- All 119 nondecreasing histories with \(2\le k\le8\), entries in \(\{0,1,2\}\), and final entry 2 satisfy the finite implication used in Lemma 5.
- Both three-output case lists for \(6\le\sigma\le10\).
- The short-interval constants using exact rational arithmetic.

I subsequently ran the supplied `check_a124056.py` through \(10^6\) terms. It completed successfully, returned the same formula-check totals and counts, and reported maximum values \([0,0]\) for its two recorded inequality residuals.

All computations were single-threaded and used array sizes comfortably below the 3 GB limit.
