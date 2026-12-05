> Public-export note: these are working notes written by AI instances. "Refereed" in them means checked by
> a second AI instance, not by a human referee. The top-level README gives the current status of each result.

# A second, independent proof that every positive integer occurs in the factor-counting sequence (OEIS A124056)

*Draft 5 (2026-12-05): draft 4 with the final Lean references and the prior-art framing in the title. Every
statement is followed by the Lean declaration (library `lean/FactorCounting`, Lean 4 + Mathlib) that proves it.*

## Abstract

Let a(1) = 1 and let a(n+1) be the number of indices j <= n such that a(j) divides a(n) (OEIS A124056). We give
an independent proof that every positive integer occurs in this sequence, the question asked by A. Della Corte
on MathOverflow (question 376929). A different proof was published on 2026-11-17, shortly before ours (see Related work). Our
proof is elementary. It combines a structure theorem for a hypothetical counterexample
(finitely many "minimal" values and a periodic confinement of all values), two counting theorems that hold
unconditionally — a small-mass dichotomy derived from the injectivity of consecutive pairs, and a theorem
saying that terms with few prime factors keep occurring at a polynomial rate — and a Chebyshev-strength
estimate for sums over integers with a prescribed number of prime factors. The argument is ineffective: it
gives no bound on the first occurrence of a given integer. The whole proof, including the final assembly, has
been formalised in Lean 4 with Mathlib (MainTheorem.lean: `FactorCounting.official`, `FactorCounting.every_positive_integer_appears`).

## 1. Introduction

We index from 0: F(0) = 1 and, for n >= 0,

    F(n+1) = #{ j : 0 <= j <= n, F(j) | F(n) }.

So F(n) = a(n+1) for the sequence A124056 of the OEIS (L. Quet, 2006): 1, 1, 2, 3, 3, 4, 4, 5, 3, 5, 4, 6, 7, 3, 6,
9, 7, 4, ... The count includes j = n. A. Della Corte ("Factor-counting sequence", MathOverflow question 376929,
2020) asked (1) whether every positive integer occurs, (2) how fast M_n = max_{j<n} F(j) grows, and (3) which
integers occur with positive density. In the comments, I. Bogdanov observed M_n >= sqrt(n - 1) by pigeonhole,
and the asker noted the reduction "every prime occurs => 3 occurs infinitely often => every integer occurs"
(our Proposition 3.1). The question was restated by M. Sommacal (MathOverflow 515669, 2026). There are no answers on MathOverflow as of
2026-12-05. The three questions now stand as follows.
- (1) Yes: every positive integer occurs. We give a second proof, after the one cited under Related work
  [Lean: `MainTheorem.official`].
- (3) None: every value v has density zero, occ_N(v) = o(N), so no integer occurs with positive density. This is
  notes/05's theorem (Section 12.5), machine-checked [Lean: `DensityZero.density_zero`;
  explicit forms `DensityThree.occ_three_le'` and `DensityAll.occ_le_few'`].
- (2) Open. Known: sqrt(n - 1) <= M_n <= n, and M_n >= X_f(n) >= n^{c/log log n} (Section 12.4). The data
  suggest M_n = n^{1-o(1)} (Section 13, (O-a)).

**Main Theorem.** For every integer m >= 1 there is n with F(n) = m. [Lean: `FactorCounting.official :
∀ m ≥ 1, ∃ n, OMA.S_mo_376929.F n = m` and the recurrence form `FactorCounting.every_positive_integer_appears`
(MainTheorem.lean); proofs `FinalL.main_L` and `main_of_density NT.Kf NT.hKf NT.hdensf`; `Main` is defined in
Dichotomy.lean, and `F` in Basic.lean equals the official `OMA.S_mo_376929.F` (Bridge.lean, `F_eq_official`).
A single-file version, `proofs/mo-376929.lean`, passed the official Left to Solve checker (pull request 192549).]

*Related work.* A complete proof, with a Lean formalisation, was published on 2026-11-17/18 in the repository
the-omega-institute/trureturing (issue #31349, Lean pull request #31463, theorem `full_positive_occurrence`).
That proof assumes that 3 occurs only finitely often and takes q = the lcm of the terms followed by 3. It
shows that no term is ≡ 1 (mod q), bounds the counters by a rank argument and a weight over ordered prime
words, and bounds the prefix maximum by a fractional-moment argument with distinct predecessors. Our proof was
found independently. Its first half is close to that route: our confinement modulo P (Lemma 3.4) and
multiplicity bound (Theorem 3.8) play the roles of their residue-class step and weight bound. Our second half
is different: it uses the unconditional small-mass dichotomy (Theorem E), the window inequality for the
counter (Section 6), and a density lemma for integers with few prime factors (Section 5), in place of moments.
Both proofs are ineffective in the same way (Remark 11.1).

*Idea of the proof.* If some value occurred infinitely often, a classical argument (Section 3.1) would show
that every integer occurs. So assume that every value occurs only finitely often. Then the values that have
no proper divisor > 1 among the values are finitely many, every value is divisible by one of them, and no
value is congruent to 1 modulo a fixed integer P (Section 3). Consequently the successors of a value v
cannot run through P consecutive integers, which gives a bound occ(v) <= (2 J tau(v))^{Omega(v)} on the total
number of occurrences of v, uniformly in time. In particular a term with few prime factors is followed by a
small term, and small values occur only boundedly often over all time.

On the other hand, two unconditional theorems hold. Theorem E (Section 4): if most of the first N terms were
large, then some small value would have to be extremely frequent, otherwise the consecutive pairs
(F(n), F(n+1)), which are pairwise distinct, would be confined to too small a set. Theorem F (Section 8):
for all large N, at least N^{0.1} of the terms F(n) with n in the window (N^{0.8}, N] have fewer than K ~ 8000 log log N prime factors. The
proof of Theorem F uses the *counter* c_n(v) = #{j <= n : F(j) | v}. It moves in unit steps, and v's own
occurrences turn counter readings into terms. If almost all terms had at least K prime factors, the counter
of every v would have to skip almost all integers — those with fewer than K prime factors have density
1 - o(1/log N) in every interval of length >= N^{0.01} (Section 5) — so v's own occurrences would be rare
compared with those of its divisors. A one-line weighted summation (Section 7) then contradicts Theorem E.
The specific rule of the sequence enters this part in one place only (Lemma 6.1): the counter moves in unit
steps, and an occurrence of v outputs the current value of v's counter. This step is shared with the proof
cited under Related work.

Finally, the N^{0.1} terms with few prime factors given by Theorem F are followed by terms of size
exp(O(K^2)), while in a counterexample terms of that size occur at most exp(O(K^4)) = N^{o(1)} times in total.
This contradiction proves the theorem.

## 2. Notation and basic facts

Throughout, n, j, t, N, T denote non-negative integers, and m, v, d, e, x denote positive integers.
tau(x) is the number of divisors and Omega(x) the number of prime factors counted with multiplicity.

* occ_n(d) = #{ j <= n : F(j) = d }   [Lean: `occ n d`].
* c_n(x) = #{ j <= n : F(j) | x } = sum_{d | x} occ_n(d), the *counter* of x, defined for every integer
  x >= 1   [Lean: `D n x`, `D_eq_sum`].

**Lemma 2.1.** (a) F(n+1) = c_n(F(n)) = sum_{d | F(n)} occ_n(d). (b) F(n) <= n + 1. (c) F(1) = 1,
F(2) = 2, F(n) >= 3 for n >= 3; hence occ_n(1) = 2 for n >= 1 and occ_n(2) = 1 for n >= 2.
(d) For n >= 1: F(n+1) = 2 + sum_{d | F(n), d > 1} occ_n(d).
[Lean: `F_succ`, `F_succ_sum`, `F_le`, `F_one`, `F_two`, `three_le_F`, `occ_one`, `occ_two`, `F_succ_two_add`]

*Proof.* (a) is the definition, after partitioning the counted indices by the value F(j). (b) F(n+1)
counts a subset of {0, ..., n}. (c) F(1) = #{0}, F(2) = #{0, 1}, F(3) = #{0, 1, 2}. For n >= 2 the indices
0, 1 and n are counted and F(n) >= 2, so F(n+1) >= 3. (d) follows from (a) and (c). ∎

**Lemma 2.2 (unit steps).** For every x, c_{n+1}(x) = c_n(x) + [F(n+1) | x]. In particular c_n(x) is
nondecreasing in n, and if F(t) = v then F(t+1) = c_t(v).   [Lean: `D_succ`, `D_mono`, `counter_hit_value`]

**Lemma 2.3 (successors of a value).** If F(a) = F(b) = v with a < b, then
F(b+1) - F(a+1) = #{ j in (a, b] : F(j) | v } >= 1.   [Lean: `succ_diff`, `succ_lt_succ`]

**Corollary 2.4 (pair injectivity).** The map n -> (F(n), F(n+1)) is injective.   [Lean: `pair_injective`]

**Lemma 2.5 (counter visits).** Let x >= 2 and s <= N. Every integer y with c_s(x) < y <= c_N(x) equals
c_t(x) for exactly one t in (s, N], and that t satisfies F(t) | x.
[Lean: `counter_hit_exists`, `counter_hit_unique`]
*Proof.* By Lemma 2.2 the counter moves from c_s(x) to c_N(x) in steps of 0 or 1. The steps of size 1 are
exactly the times t with F(t) | x. ∎

## 3. The structure of a counterexample

Write (FM) for the hypothesis "every value occurs only finitely often", i.e. for every v there is N with
F(n) != v for all n > N   [Lean: `NotH2`].

### 3.1 Reduction

**Proposition 3.1.** If some value occurs infinitely often, every positive integer occurs. Equivalently:
if some positive integer never occurs, then (FM) holds.   [Lean: `main_of_H2`, `notH2_of_not_main`]

*Proof.* Among the values occurring infinitely often, choose v minimal for divisibility. Its proper divisors
> 1 occur only finitely often, so after some time T none of them occurs. By Lemma 2.3, the successors of the
occurrences of v after T then increase by exactly 1 each time, so every sufficiently large integer is a term.
In particular infinitely many distinct primes occur. At the first occurrence t >= 2 of a prime p, Lemma 2.1(d)
gives F(t+1) = 2 + occ_t(p) = 3. So 3 occurs infinitely often. At the k-th occurrence of 3 (k >= 1, at a time
>= 3) the successor is 2 + k, since the divisors of 3 are 1 and 3. Hence every integer >= 3 occurs, and 1, 2
occur at the start. ∎

### 3.2 Minimal values and confinement

A *minimal value* is a value w >= 2 such that every value dividing w is 1 or w   [Lean: `IsMinimalValue`].

**Lemma 3.2.** If F(t) = w with t >= 2, w is a minimal value, and t is the first occurrence of w, then
F(t+1) = 3.   [Lean: `first_primitive_three`]
*Proof.* By Lemma 2.1(d), F(t+1) = 2 + occ_t(w) + (occurrences up to t of proper divisors > 1 of w) = 2 + 1 + 0. ∎

**Lemma 3.3.** Under (FM) there is B such that every minimal value is <= B. Consequently every value v >= 2
has a divisor e with 2 <= e <= B.   [Lean: `minimal_le`, `small_divisor`]
*Proof.* Let N_3 be such that F(n) != 3 for n > N_3. If w is minimal with first occurrence t, then
t >= 2 (since F(0) = F(1) = 1), and F(t+1) = 3 by Lemma 3.2, so t + 1 <= N_3 and w = F(t) <= t + 1 <= N_3.
For the second claim, use strong induction on v: if v is minimal, take e = v. Otherwise some value F(j)
with 1 < F(j) < v divides v, and its small divisor divides v. ∎

**Lemma 3.4 (confinement).** Under (FM), let P >= 2 be any common multiple of 2, 3, ..., B (for instance B!;
Lean uses (B + 2)!). Then no term F(n) >= 2 satisfies F(n) ≡ 1 (mod P).   [Lean: `no_value_one_mod`]
*Proof.* A term F(n) >= 2 has a divisor e in [2, B], and e | P. If F(n) ≡ 1 (mod P), then e | 1. ∎

**Lemma 3.5 (runs).** Let 1 <= a <= b with F(a) = F(b) = v, and suppose that no proper divisor of v other
than 1 occurs at a time in (a, b]. Then F(b+1) - F(a+1) = occ_b(v) - occ_a(v), and every integer in
[F(a+1), F(b+1)] is a term.   [Lean: `freeze`, `run_values`]
*Proof.* Under the hypothesis, the indices j in (a, b] with F(j) | v are exactly the occurrences of v, so the
first claim is Lemma 2.3. For the second, apply Lemma 2.3 to consecutive occurrences: their successors differ
by exactly 1, and each successor is a term. ∎

**Lemma 3.6 (run bound).** Under (FM), with P as in Lemma 3.4: in the situation of Lemma 3.5,
occ_b(v) + 1 < occ_a(v) + P.   [Lean: `run_bound`, `occ_run_bound`]
*Proof.* Otherwise the interval [F(a+1), F(b+1)] consists of terms, all >= 2, and has at least P elements,
so it contains an integer ≡ 1 (mod P). This contradicts Lemma 3.4. ∎

### 3.3 The multiplicity bound

Let E_N(v) = sum_{d | v, 1 < d < v} occ_N(d).

**Lemma 3.7.** Under (FM), with P from Lemma 3.6: occ_N(v) <= (P - 1)(1 + E_N(v)) for all v >= 2 and all N.
[Lean: `occ_le_mul`]
*Proof.* Split the occurrences of v up to time N into maximal groups such that no proper divisor > 1 of v
occurs between two members of the same group. By Lemma 3.6 each group has at most P - 1 members. Consecutive
groups are separated by at least one occurrence of a proper divisor > 1 of v, so there are at most
1 + E_N(v) groups. ∎

**Theorem 3.8 (multiplicity bound).** Under (FM) there is J >= 1 such that for all v >= 2 and all N,
    occ_N(v) <= (2 J tau(v))^{Omega(v)}.   [Lean: `occ_le_pow`]
*Proof.* J = P - 1, with strong induction on v. Each proper divisor d > 1 of v has Omega(d) <= Omega(v) - 1
and tau(d) <= tau(v), so occ_N(d) <= (2 J tau(v))^{Omega(v) - 1}. There are at most tau(v) such d. Hence
occ_N(v) <= J (1 + tau(v)(2 J tau(v))^{Omega(v)-1}) <= 2 J tau(v) (2 J tau(v))^{Omega(v)-1}. ∎

**Corollary 3.9 (successor bound).** Under (FM) there is J >= 1 such that for n >= 1 and x = F(n),
    F(n+1) <= 2 + tau(x) (2 J tau(x))^{Omega(x)}.   [Lean: `theoremA`]
*Proof.* Lemma 2.1(d) and Theorem 3.8, using tau(d) <= tau(x) and Omega(d) <= Omega(x) for d | x. ∎

**Corollary 3.10.** Under (FM), with J as in Theorem 3.8 and Corollary 3.9, for every k:
(a) if n >= 1 and Omega(F(n)) < k, then F(n+1) <= V_b(J, k) := 2 + 2^k (2 J 2^k)^k;
(b) for every M and V: #{ m <= M : F(m) <= V } <= 2 + V (2 J V)^{floor(log_2 V)}.
[Lean: `succ_le_Vb`, `count_small_le`, with `Vb`, `Bd J k := 2 + Vb (2 J Vb)^{log_2 Vb}`]
*Proof.* (a) tau(x) <= 2^{Omega(x)} [Lean: `card_divisors_le_two_pow_cardFactors`]. (b) The value 1 occurs
twice. Each v in [2, V] occurs at most (2 J tau(v))^{Omega(v)} <= (2 J V)^{log_2 V} times, since tau(v) <= v
and 2^{Omega(v)} <= v [Lean: `two_pow_cardFactors_le`]. ∎

## 4. Theorem E: the small-mass dichotomy

**Theorem 4.1 (Theorem E, finite form).** Let N, V, H, D, tau_m be positive integers with
tau(F(n)) <= tau_m for all n <= N, tau_m · H <= V, and
    2 · ( floor((N+1)/(H+1)) · (floor((N+1)/D) + 1) )^2 + 2 <= N.            (E0)
Then (I) N <= 4 · #{ n <= N : F(n) <= V }, or (II) some d < D has occ_N(d) > H.   [Lean: `smallMass`]

*Proof.* Suppose both fail, and put s = #{ n <= N : F(n) <= V }, so 4s < N. Let
B = { n < N : F(n+1) > V }. The map n -> n + 1 sends [0, N) \ B injectively into {m <= N : F(m) <= V}, so
#([0, N) \ B) <= s.

*Heavy values.* Let Hv = { d : occ_N(d) > H }. Since sum_d occ_N(d) = N + 1, we have
#Hv <= floor((N+1)/(H+1)).

*Terms before large successors.* Let n be in B. By Lemma 2.1(a),
sum_{d | F(n)} occ_n(d) = F(n+1) > V >= tau_m H >= tau(F(n)) H. So some divisor d of F(n) has
occ_N(d) >= occ_n(d) > H, i.e. d is in Hv. Since (II) fails, d >= D. As F(n) <= n + 1 <= N + 1, we get
F(n) = d k with 1 <= k <= floor((N+1)/D). Hence F(n) lies in
    H' = { d k : d in Hv, 1 <= k <= floor((N+1)/D) },   #H' <= Q := floor((N+1)/(H+1)) · (floor((N+1)/D) + 1).

*Pairs.* Let B_2 = { n : n in B and n + 1 in B }. Every n < N - 1 outside B_2 lies outside B or has n + 1
outside B, so #B_2 >= (N - 1) - 2s > N/2 - 1. For n in B_2 both F(n) and F(n+1) lie in H'. By pair
injectivity (Corollary 2.4), #B_2 <= Q^2. Hence N < 2Q^2 + 2, contradicting (E0). ∎

## 5. Number-theoretic lemmas

### 5.1 A divisor bound

**Lemma 5.1.** For every k >= 0 and m >= 1: tau(m)^k <= (floor(log_2 m) + 1)^{k 2^k} · m.
[Lean: `NT.tau_pow_le` (NT/DivisorBound.lean)]
*Proof.* tau(m) = prod_{p^a || m} (a + 1). For p >= 2^k: (a+1)^k <= (2^a)^k = (2^k)^a <= p^a. For the at most
2^k primes p < 2^k: a + 1 <= floor(log_2 m) + 1. Multiply. ∎

With k = 400 this gives tau(m) <= 2^{floor(L/200)} for all m <= N + 1 once N is large (L = floor(log_2 N)).
[Lean: `NT.Sizes.tau_eventually`]

### 5.2 A Chebyshev-type bound

**Lemma 5.2.** (a) For k >= 0: k · #{ p prime : 2^k < p <= 2^{k+1} } <= 2^{k+2}.
(b) For m >= 0: sum_{p prime, 2 < p <= 2^m} 1/p <= 4 H_m, where H_m = sum_{i=1}^m 1/i.
(c) For m >= 1: prod_{p prime, p <= 2^m} p/(p - 3/2) <= 4 e^{12} m^{12}.
[Lean: `NT.cheb_block`, `NT.recip_sum_le`, `NT.euler_prod_le` (NT/ChebyshevSum.lean)]
*Proof.* (a) The product of the primes in (2^k, 2^{k+1}] is at least (2^k)^c, where c is their number, and at
most the primorial of 2^{k+1}, which is <= 4^{2^{k+1}} = 2^{2^{k+2}}. Compare exponents.
(b) Each such p lies in the block (2^k, 2^{k+1}] with k = floor(log_2(p - 1)) in [1, m). The block
contributes at most c/2^k <= 4/k by (a). Sum over k.
(c) The factor for p = 2 is 4. For p >= 3, x = 3/(2p) <= 1/2 and p/(p - 3/2) = 1/(1 - x) <= 1 + 2x <= e^{3/p}.
So the product is at most 4 exp(3 · 4 H_m) <= 4 exp(12(1 + log m)) = 4 e^{12} m^{12}, using H_m <= 1 + log m. ∎

### 5.3 Rankin's bound

**Lemma 5.3.** Let 0 <= z, let P be a finite set of primes, each > z, and let S be a finite set of positive
integers all of whose prime factors lie in P. Then
    sum_{d in S} z^{Omega(d)}/d <= prod_{p in P} p/(p - z).   [Lean: `NT.rankin` (NT/Rankin.lean)]
*Proof.* Induction on P. For P empty, S is contained in {1}. To add a prime p, write each d in S as
d = p^v e with p not dividing e. Then z^{Omega(d)}/d = (z/p)^v · z^{Omega(e)}/e, and for fixed v the map
d -> e is injective. The e satisfy the hypothesis for P. Summing over v the geometric series
sum_v (z/p)^v <= p/(p - z) gives the claim. ∎

**Corollary 5.4.** For j >= 0, 1 <= mm and D <= 2^{mm}:
    sum_{1 <= d <= D, Omega(d) = j} 1/d <= (2/3)^j · 4 e^{12} mm^{12}.
[Lean: `NT.recip_Dset_le`, `NT.recip_smallDiv_le`]
*Proof.* Lemma 5.3 with z = 3/2 and P the primes <= 2^{mm}, then Lemma 5.2(c). Each term 1/d equals
(2/3)^j (3/2)^{Omega(d)}/d. ∎

### 5.4 Small divisors and the density lemma

**Lemma 5.5.** If m >= 1, j <= K and Omega(m) >= K, then m has a divisor d with Omega(d) = j and d^K <= m^j.
In particular, with K = 200 j: d^{200} <= m.   [Lean: `exists_small_divisor` (NT/SmallDivisor.lean),
`NT.small_divisor` (NT/Density.lean)]
*Proof.* Let q_1 <= ... <= q_W (W >= K) be the prime factors of m, and d = q_1 ··· q_j. The j smallest factors
have geometric mean at most that of all factors, so d^{1/j} <= m^{1/W} <= m^{1/K}. ∎

**Lemma 5.6.** For 1 <= d, the number of multiples of d in an interval of H consecutive integers is at most
floor(H/d) + 1.   [Lean: `NT.count_multiples`, `card_multiples_Ico_le`]

**Parameters.** For N >= 2 let L = floor(log_2 N), j_N = 40 floor(log_2 L), K_N = 200 j_N (so
K_N ~ 8000 log_2 log_2 N), E_N = 2^{floor(L/100)}, and eta_N = 1/(4(L + 1)).
[Lean: `NT.jd`, `NT.Kd`, `NT.Ed`, `NT.etaD`]

**Theorem 5.7 (density lemma).** For all N >= 2^{4000}, all a >= 0 and all L' >= E_N with a + L' <= N + 1:
    4 (L + 1) · #{ m in (a, a + L'] : Omega(m) >= K_N } <= L'.
Equivalently, every interval [a, a+H) inside [1, N+1] of length H >= E_N contains at most eta_N · H integers
m with Omega(m) >= K_N. Moreover eta_N (1 + log(N+1)) <= 1/4.
[Lean: `NT.density_eventually`, `NT.windowDensity_eventually`, `NT.windowDensity_bridge`]
*Proof.* Put s = floor(L/200), t = floor(log_2 L), and D = 2^{s+1}. Every m <= N + 1 < 2^{L+1} with
Omega(m) >= K_N has, by Lemma 5.5, a divisor d with Omega(d) = j_N and d^{200} <= m <= N + 1 <= D^{200}
(because N + 1 <= 2^{L+1} and 200(s + 1) >= L + 1), so d <= D. By Lemma 5.6 the count is at most
    sum_{d <= D, Omega(d) = j_N} (L'/d + 1) <= L' · (2/3)^{40 t} · 4 e^{12} (s+1)^{12} + D
(Corollary 5.4 with mm = s + 1). Now (2/3)^{40} <= 2^{-23}, so (2/3)^{40t} <= 2^{-23t} <= (2/L)^{23}, because
L < 2^{t+1}. Also e^{12} <= 2^{18}, s + 1 <= L and L + 1 <= 2L. Hence the first term, multiplied by 4(L+1),
is at most 2^{46} L'/L^{10} <= L'/2, which already holds for L >= 27. For the second term, L' >= E_N >= 2^{2s}
and 16(L + 1) <= 2^s for s >= 17 (true since L >= 4000 gives s >= 20), so 4(L + 1) D <= L'/2. The binding
condition is s >= 17, which the hypothesis N >= 2^{4000} covers with room to spare. Finally log(N+1) <= (L+1) log 2 and N >= 8 give
eta_N(1 + log(N+1)) <= 1/4. ∎

## 6. The window inequality

Fix K and write Phi = { y : Omega(y) < K } ("low"). For T <= N and v >= 2 define, over the window (T, N]:
* h(v) = #{ t in (T, N] : F(t) = v },
* P(v) = #{ t in (T, N] : F(t) | v, 1 < F(t) < v },
* x(v) = #{ t in (T, N] : F(t) = v, F(t+1) in Phi }.
[Lean: `winH`, `winP`, `winX` (WindowCounter.lean)]

**Lemma 6.1.** For 1 <= T <= N and v >= 2: c_N(v) = c_T(v) + h(v) + P(v), and
    #{ y in (c_T(v), c_N(v)] : y in Phi } <= P(v) + x(v).   [Lean: `window_length`, `window_hits`]
*Proof.* The first identity holds because the divisor events in the window are occurrences of v or of
proper divisors > 1 (F(t) >= 2 for t >= 2). For the second: by Lemma 2.5 each y in the interval equals
c_t(v) for a unique t in (T, N] with F(t) | v. If F(t) = v, then y = F(t+1) by Lemma 2.2, so y in Phi
means that t is counted in x(v). Otherwise t is counted in P(v). ∎

**Theorem 6.2 (window inequality).** Suppose 1 <= T <= N, v >= 2, 0 <= eta <= 1/2, and that every interval
[a, a+H) with 1 <= a, a + H <= N + 2 and H >= E contains at most eta·H integers outside Phi. Then
    h(v) <= (eta/(1 - eta)) P(v) + E + 2 x(v).   [Lean: `window_density`, hypothesis `WindowDensity`]
*Proof.* The interval (c_T(v), c_N(v)] has length h + P (Lemma 6.1) and lies in [1, N+1] (Lemma 2.1(b)). If
h + P < E, then h < E. Otherwise it contains at least (1 - eta)(h + P) elements of Phi. By Lemma 6.1 this is
at most P + x, so h <= (eta/(1-eta)) P + x/(1 - eta) <= (eta/(1-eta)) P + 2x. ∎

**Lemma 6.3.** sum_v x(v) <= #{ n in [T+2, N+1] : Omega(F(n)) < K } <= #{ n in (T, N] : Omega(F(n)) < K } + 1.
[Lean: `sum_winX_le`]
*Proof.* Each t in (T, N] is counted in at most one x(v), namely for v = F(t), and only if Omega(F(t+1)) < K.
The map t -> t + 1 is injective with values in [T+2, N+1]. The only value possibly outside (T, N] is N + 1. ∎

## 7. A weighted summation lemma

**Lemma 7.1.** Let W >= 2, kappa >= 0 with kappa · sum_{t=2}^{W} 1/t <= 1/2, and let h, a : [2, W] -> [0, ∞)
satisfy h(v) <= kappa · sum_{e | v, 2 <= e < v} h(e) + a(v) for all v. Then
    sum_{v=2}^{W} h(v)/v <= 2 sum_{v=2}^{W} a(v)/v.   [Lean: `weighted_sum` (WeightedSum.lean)]
*Proof.* Let S = sum h(v)/v. Then
sum_v (1/v) sum_{e | v, e < v} h(e) = sum_e (h(e)/e) sum_{2 <= t <= W/e} 1/t <= S · sum_{t=2}^{W} 1/t.
So S <= kappa S sum_{t=2}^{W} 1/t + sum a(v)/v <= S/2 + sum a(v)/v. ∎

## 8. Theorem F

**Theorem 8.1 (finite form).** Let 1 <= T <= N, K, E, V, H, D, tau_m be positive integers and
0 <= eta <= 1/2. Put Hs = sum_{t=2}^{N+1} 1/t and X = #{ n in (T, N] : Omega(F(n)) < K }. Assume:
the density hypothesis of Theorem 6.2 with Phi = {Omega < K}; (eta/(1-eta)) Hs <= 1/2; the hypotheses of
Theorem 4.1 for (N, V, H, D, tau_m), with V <= N + 1 and D <= N + 2; and
    (H4) 4 ( T + 1 + V · 2(E · Hs + 2(X + 1)) ) < N,
    (H5) T + 1 + D · 2(E · Hs + 2(X + 1)) <= H.
Then False — i.e. these hypotheses are incompatible.   [Lean: `theoremF_core` (TheoremF.lean)]
*Proof.* Let W = N + 1, kappa = eta/(1-eta), and a(v) = E + 2 x(v). By Theorem 6.2, h(v) <= kappa P(v) + a(v)
for 2 <= v <= W, and P(v) = sum_{e | v, 2 <= e < v} h(e). Lemma 7.1 gives
S := sum_{v=2}^{W} h(v)/v <= 2(E Hs + 2 sum_v x(v)) <= 2(E Hs + 2(X + 1)) (Lemma 6.3).
Hence for every v <= W, h(v) <= v S.
(I) fails: #{n <= N : F(n) <= V} <= (T + 1) + sum_{2 <= v <= V} h(v) <= T + 1 + V S, and (H4) gives
4 · that < N.
(II) fails: for 2 <= d < D, occ_N(d) <= occ_T(d) + h(d) <= T + 1 + D S <= H by (H5); and occ_N(1) = 2 <= H
(Lemma 2.1(c)).
This contradicts Theorem 4.1. ∎

**Parameters.** With L = floor(log_2 N): T = 2^{floor(4L/5)}, V = 2^{floor(17L/20)}, H = 2^{floor(21L/25)},
D = 2^{floor(7L/10)}, tau_m = 2^{floor(L/200)}, E = E_N = 2^{floor(L/100)}, b_N = 2^{floor(L/10)},
eta = eta_N = 1/(4(L+1)), K = K_N.   [Lean: `NT.Sizes.Tp`, `Vp`, `Hp`, `Dp`, `τp`, `Ep`, `bp`, `ηp`]

**Lemma 8.2.** There is L_0 such that for all N with L = floor(log_2 N) >= L_0 the parameters above satisfy every
numerical hypothesis of Theorem 8.1 whenever X < b_N, and moreover (eta/(1-eta)) Hs <= 1/2.
[Lean: `NT.Sizes.sizes_eventually`, `NT.Sizes.eta_eventually`, `NT.Sizes.tau_eventually`]
*Proof.* Recall 2^L <= N < 2^{L+1}, and 2^{floor(cL)} <= 2^{cL}, 2^{floor(cL)} >= 2^{cL - 1}.
(i) 1 <= T <= 2^L <= N, D >= 1, V <= 2^L <= N + 1, D <= N + 2.
(ii) tau_m H = 2^{floor(L/200) + floor(21L/25)} <= 2^{floor(L/200 + 21L/25)} <= 2^{floor(17L/20)} = V, since
     1/200 + 21/25 = 0.845 <= 0.85.
(iii) Divisor bound: by Lemma 5.1 with k = 400, for 1 <= m <= N + 1,
     tau(m)^{400} <= (L + 2)^{400·2^{400}} · 2^{L+1}  and  tau_m^{400} = 2^{400 floor(L/200)} >= 2^{2L - 400}.
     So tau(m) <= tau_m holds under the explicit largeness condition
         (L + 2)^{400·2^{400}} <= 2^{L - 401}.                                          (L_0)
     This condition fixes L_0. It is astronomical: L_0 is far larger than 2^{400}. It dominates the other
     thresholds of this lemma (L >= 107, 110, 150) and of Theorem 5.7 (L >= 4000).
(iv) (E0): floor((N+1)/(H+1)) <= 2^{L+1}/2^{21L/25 - 1} = 2^{4L/25 + 2} and
     floor((N+1)/D) + 1 <= 2^{L+1}/2^{7L/10 - 1} + 1 <= 2^{3L/10 + 3}, so
     2·(...)^2 + 2 <= 2·2^{2(0.46L + 5)} + 2 <= 2^{0.92L + 12} <= 2^L <= N once L >= 150.
(v) Hs = sum_{t=2}^{N+1} 1/t <= log(N+1) <= (L+1) log 2 <= L + 1 [Lean: `NT.Sizes.Hs_le`]. Since eta <= 1/4,
     eta/(1-eta) <= 2 eta, so (eta/(1-eta)) Hs <= 2 eta (L+1) = 1/2.
(vi) S := 2(E Hs + 2(X + 1)) with X < b = 2^{floor(L/10)}: S <= 2(2^{L/100}(L+1) + 2·2^{L/10} + 2) <= 8·2^{L/10}
     once 2^{L/100}(L+1) <= 2^{L/10} (large L).
     (H4): 4(T + 1 + V S) <= 4(2^{0.8L} + 1 + 8·2^{0.95L}) <= 40·2^{0.95L} < 2^L <= N once L >= 107.
     (H5): T + 1 + D S <= 2^{0.8L} + 1 + 8·2^{0.8L} <= 10·2^{0.8L} <= 2^{0.84L - 1} <= H once L >= 110. ∎

**Theorem 8.3 (Theorem F).** For all large N,
    #{ n in (T, N] : Omega(F(n)) < K_N } >= b_N = 2^{floor(log_2 N / 10)},   T = 2^{floor(4L/5)} ~ N^{0.8};
in particular #{ n in (0, N] : Omega(F(n)) < K_N } >= b_N.
[Lean: `TheoremF Kd b` (MainOfF.lean), discharged in Final.lean]
*Proof.* By Theorem 5.7 the density hypothesis holds with E_N, eta_N, Phi = {Omega < K_N}. If
X < b_N, then Lemma 8.2 provides all the other hypotheses of Theorem 8.1, a contradiction. So
X >= b_N, and X counts a subset of (0, N]. ∎

## 9. Proof of the Main Theorem

**Lemma 9.1.** For every J >= 1 there is N_1(J) such that Bd(J, K_N) < b_N for all N >= N_1(J), where
Bd(J, k) = 2 + V_b (2 J V_b)^{floor(log_2 V_b)} and V_b = V_b(J, k) = 2 + 2^k (2 J 2^k)^k.
[Lean: `NT.Growth.hgrow_Kd`, `NT.Growth.hgrow_eventually`]
*Proof.* V_b <= 2^{P(k)} with P(k) = k(k + J + 2) + 2, and Bd <= 2^{P(P(k))}, a polynomial of degree 4 in k.
With k = K_N = O(log log N), this is 2^{O((log log N)^4)} < 2^{floor(L/10)} for large N. ∎

**Proof of the Main Theorem.** Suppose some positive integer never occurs. By Proposition 3.1, (FM) holds.
Let J be as in Theorem 3.8 and Corollary 3.9. Take N at least the threshold of Theorem 8.3 and at least N_1(J)
of Lemma 9.1, so that Bd(J, K_N) < b_N. Theorem 8.3 gives at least b_N indices n in (0, N] with Omega(F(n)) < K_N. By
Corollary 3.10(a), each of these is followed by a term F(n+1) <= V_b(J, K_N), at the distinct times
n + 1 <= N + 1. So #{ m <= N+1 : F(m) <= V_b } >= b_N. Corollary 3.10(b) bounds this number by Bd(J, K_N),
for all time. Hence b_N <= Bd(J, K_N) < b_N, a contradiction. ∎
[Lean: `main_of_F` (MainOfF.lean) with `hgrow` from `NT.Growth.hgrow_Kd`]

## 10. Formal verification

All statements above are proved in Lean 4 with Mathlib, in the library `lean/FactorCounting`. No `sorry` is
used, and the axioms are exactly `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`).

| Paper | Lean declaration | File |
|---|---|---|
| Lemma 2.1–2.3 | `F_succ_sum`, `F_le`, `three_le_F`, `occ_one`, `F_succ_two_add`, `D_succ`, `succ_diff` | Basic.lean |
| Cor 2.4 | `pair_injective` | Distinct.lean |
| Lemma 2.5 | `counter_hit_exists`, `counter_hit_unique`, `counter_hit_value` | Counter.lean |
| Prop 3.1 | `main_of_H2`, `notH2_of_not_main`, `main_iff_H2` | Dichotomy.lean, NotH2.lean |
| Lemma 3.2–3.6 | `first_primitive_three`, `minimal_le`, `small_divisor`, `no_value_one_mod`, `run_values`, `run_bound`, `occ_run_bound` | Basic.lean, Runs.lean |
| Lemma 3.7 | `occ_le_mul` | Multiplicity.lean |
| Thm 3.8, Cor 3.9 | `occ_le_pow`, `theoremA` | TheoremA.lean |
| Cor 3.10 | `succ_le_Vb`, `count_small_le`, `two_pow_cardFactors_le`, `card_divisors_le_two_pow_cardFactors` | MainOfF.lean |
| Thm 4.1 (E) | `smallMass` | SmallMass.lean |
| Lemma 5.1 | `NT.tau_pow_le`, `NT.Sizes.tau_eventually` | NT/DivisorBound.lean, NT/Sizes.lean |
| Lemma 5.2 | `NT.cheb_block`, `NT.recip_sum_le`, `NT.euler_prod_le` | NT/ChebyshevSum.lean |
| Lemma 5.3, Cor 5.4 | `NT.rankin`, `NT.recip_Dset_le`, `NT.recip_smallDiv_le` | NT/Rankin.lean, NT/Density.lean, NT/DensityWindow.lean |
| Lemma 5.5, 5.6 | `exists_small_divisor`, `card_multiples_Ico_le`, `card_bigOmega_le_real` (also `NT.small_divisor`, `NT.count_multiples`) | NT/SmallDivisor.lean, NT/Density.lean |
| Thm 5.7 | `NT.density_eventually`, `NT.windowDensity_eventually`, `NT.windowDensity_bridge` | NT/Density.lean, NT/DensityWindow.lean |
| Lemma 6.1–6.3, Thm 6.2 | `window_length`, `window_hits`, `window_density`, `sum_winX_le`, `WindowDensity` | WindowCounter.lean |
| Lemma 7.1 | `weighted_sum` | WeightedSum.lean |
| Thm 8.1 | `theoremF_core` | TheoremF.lean |
| Lemma 8.2 | `NT.Sizes.sizes_eventually`, `NT.Sizes.eta_eventually` | NT/Sizes.lean |
| Lemma 9.1 | `NT.Growth.hgrow_Kd` | NT/Growth.lean |
| Thm 8.3 (L-family) | `theoremF_L` | FinalL.lean |
| Main Theorem | `main_of_F` + `hgrow_Kd` → `FinalL.main_L`; `main_of_density NT.Kf NT.hKf NT.hdensf` (M^100 family); `official`, `every_positive_integer_appears`, `main_iff_official`, `F_eq_official` | MainOfF.lean, FinalL.lean, Final.lean, NT/FinalDensity.lean, MainTheorem.lean, Bridge.lean |
| single file | `proofs/mo-376929.lean` (official checker passed; PR 192549) | — |
| 12.1 (Localised confinement) | `minimal_divisor`, `localised_divisor`, `localised_prime`, `localised_not_coprime` | Localised.lean |
| 12.2-12.3 (elementary parts) | `localised_count` (counting form behind H''), `localised_window`, `localised_window'` (the finite statement into which (FL) is plugged; (FL) itself is cited) | Localised.lean |
| Remark 11.1 (effective, tower type) | `next_three_explicit`, `first_occurrence_explicit`, `theoremF_explicit`; window chain `run_bound_win`, `occ_le_mul_win`, `occ_le_pow_win`, `count_lowOmega_win` | Effective.lean, EffWindow.lean |
| 12.4 upper bound (D3') | `occ_three_le`, `occ_three_le'` (notes/07) | DensityThree.lean |
| 12.5 (density zero) | `density_zero` (notes/07); `occ_le_few`, `occ_le_few'` (notes/07) | DensityZero.lean, DensityAll.lean |
| scope (Ω-world = merge_1, 13 (O-e); notes/05 §14 with Y = 1) | `Merge.omega_primes_recur`, `Merge.omega_all` (every positive integer occurs in a(n+1) = #{j <= n : Omega(a(j)) <= Omega(a(n))}) | Merge/OmegaStmt.lean, Merge/OmegaRank.lean, Merge/OmegaMain.lean |
| scope (heap-ancestor tree, 13 (O-e)) | `Tree.no_recurrence`, `Tree.finite_occurrences` (notes/07): in the tree world no value recurs | Tree/NoRecurrence.lean |

*Building.* Each module is compiled with `lean -o` inside the Mathlib project whose path is given in
`lean/build.sh`, one process at a time, in dependency order (`lean/build.sh` lists the order). The `NT/`
modules are built in the order Rankin, ChebyshevSum, Density, SmallDivisor, DivisorBound, Sizes, Growth,
DensityWindow (the last one after WindowCounter), FinalDensity; then Final, FinalL, Bridge and MainTheorem.

*The parameter families of the formal proof.* The chain is closed twice. `FinalL.main_L` uses exactly the
family of this paper: `theoremF_L` is Theorem 8.3 with K = Kd, E = Ed, b = 2^{floor(L/10)}, and
`NT.Growth.hgrow_Kd` is Lemma 9.1. The second assembly (`main_of_density`, Final.lean) runs Theorem 8.1
along the subsequence N = M^{100}, with E = M, T = M^{80}, V = M^{85}, H = M^{84}, D = M^{70}, tau_m = M,
b = M^{10}, and K = NT.Kf(M) (= K_N for N = M^{100} and M large, and 0 below a threshold; the truncation only
serves the side condition K^5 <= 100 log_2 M + 100). The density input is Theorem 5.7 at N = M^{100}, which
applies because E_N <= M and the density hypothesis is monotone in the length threshold. The paper presents
the family of NT/Sizes.lean (L = floor(log_2 N)), which keeps N arbitrary. The two families are instances of
the same finite Theorem 8.1. Each needs only the eventual size inequalities of Lemma 8.2 (or their M-forms),
so they prove the same theorem.

## 10A. Comparison with the prior proof

We restate the prior proof (the-omega-institute/trureturing, issue 31349, 2026-11-17; Lean PR 31463, theorem
`full_positive_occurrence`) in our notation. The authors index from 1; F(n) = a_{n+1}.
- *(R) Rank lemma.* If no term h > 1 among the first N terms is ≡ 1 (mod q), then
  c_t(v) <= q · sum_{d | v, d < v} occ_t(d) for t <= N - 1 and v >= 2. The indices counted by c_t(v), listed in
  time order, have rank j = c_i(v). An occurrence of v at rank j outputs j, so every rank ≡ 1 (mod q) belongs to a
  proper divisor.
- *(W) Weight bound.* With b(v) the number of orderings of the prime factors of v and W_A(v) = A^{Omega(v)} b(v),
  A = q + 1: cutting prime words gives q sum_{d | v, d < v} W_A(d) <= W_A(v), hence c_t(v) <= 2 W_A(v).
- *(Mo) Moment.* For some r > 1 and s = 1/(2r): W_{2A}(v) <= v^r and sum_v W_A(v)^s v^{-σ} < ∞ for σ > 1.
- *(B) Bounded maximum.* Each occurrence of d has a distinct predecessor value v <= M_N with d <= 2W_A(v).
  With the moment (Markov) and tau(m) <= C_ε m^ε this gives max_d occ(d) <= C_q M_N^{1-δ}, hence
  M_N <= B_q for every N, as long as the first N terms avoid the class 1 mod q.
- *(C) Closing.* If 3 occurs finitely often, let q be the lcm of the terms followed by 3. Then no term is ≡ 1
  (mod q), so M_N stays bounded, contradicting M_N → ∞.

Correspondence:

| role | prior proof | this paper |
|---|---|---|
| reduction to "3 recurs" | (C) | Proposition 3.1 |
| confinement of a counterexample | q = lcm of the terms followed by 3 | P = common multiple of 2..B (Lemmas 3.3-3.4); the same set up to the modulus |
| counter with forbidden outputs | (R), class 1 mod q, factor q | runs (Lemmas 3.5-3.7, factor P - 1) under (FM); window inequality (Theorem 6.2), forbidden set Omega >= K, factor -> 0, unconditional |
| multiplicative weight | W_A = (q+1)^{Omega} b(v) | Theorem 3.8: (2 J tau(v))^{Omega(v)} |
| pair injectivity | distinct predecessors in (B) | Theorem E (Theorem 4.1), Corollary 3.10 |
| analytic input | fractional moment, tau <= C m^ε | Rankin + Chebyshev (Section 5), divisor bound |
| contradiction | M_N bounded vs M_N → ∞ | >= N^{0.1} low-Omega terms (Theorem F) vs N^{o(1)} small values |

The prior proof is shorter. It needs no unconditional theorem: Theorems E and F are replaced by a size argument
under the hypothesis. Our proof contains unconditional statements about the actual sequence (Theorems E and F;
see also the scope note) that the prior proof does not give.

Conversely, (R)+(W)+(B) is a clean finite-prefix statement: if the first N terms avoid the class 1 (mod q), then
M_N <= B_q. Together with M_N >= sqrt(N - 1) (Bogdanov) it gives an explicit unconditional statement: *for every
q >= 2 there is a term F(i) > 1 with F(i) ≡ 1 (mod q) and i <= B_q^2 + 2.* With q = lcm(2..y), some early term
has least prime factor > y.

## 11. Remarks

1. *Effectivity.* As written, the proof is by contradiction: the constant J of Theorem 3.8 depends on the
   hypothetical counterexample. A finite-horizon reading, however, gives a computable, tower-type bound
   (notes/04 §31, refereed in notes/06 Part 7). Its key step is a *localised confinement*.
   - Suppose no 3 occurs at times in (T, N+1].
   - For t in (T, N], let w be the divisibility-minimal value >= 2 among F(0..t) that divides F(t).
   - The first occurrence of w is followed by 3, so it lies before T and w <= T. Hence F(t) ≢ 1 mod lcm(2..T).
   - Sections 3-9 then run inside the window (T, N] with J = lcm(2..T) - 1. So a 3 occurs before
     Phi(T) = max(N_F, exp(C T^2 (log T)^2)), with N_F the explicit threshold of Theorem 8.3 (log_2 lcm(2..T)
     = O(T) by the primorial bound).
   - Iterating, the integer k first occurs within an explicit tower of height about k, and
     m3(N) >= (1/2 - o(1)) log* N - O(1).
   - [Lean: `Effective.next_three_explicit`, `Effective.first_occurrence_explicit`, all constants explicit,
     no sieve.] Precisely: for every T >= 1 some j in (T, max(NF, PhiT(T)) + 3] has F(j) = 3, and every k >= 1
     occurs by time Gstep^[k](3) + 1, where NF = 2^(2^1626 + 400), Gstep(T) = max(NF, PhiT(T)) + T + 3,
     PhiT(T) = 2^2^max(128, 40 D), D = P_J(P_J(8000)), P_J(x) = x(x+J+2)+2, J = (T+1)! + T. The Lean version uses the modulus (T+1)! instead of lcm(2..T), i.e. J = (T+1)! + T, so its
     Phi(T) = max(2^(2^1626+400), 2^2^max(128, 40 D)) with D = P_J(P_J(8000)), P_J(x) = x(x+J+2)+2. That is
     doubly exponential in a polynomial in T!, coarser than the bound above but of the same tower type
     after iteration. The window chain (run bound, multiplicity, (2J'tau)^Omega, closing count, with
     pre-window occurrences entering only through occ_T(d) <= T+1) is `EffWindow.lean`.
   Section 12 improves this to a quasi-polynomial bound (k first occurs by k^{C log log k}) using a sieve.
   That bound (Theorem H'', 12.3) is refereed but not formalised; only its elementary parts are (Localised.lean).
   The prior proof also localises (with q = lcm(2..T): terms at times <= T are <= T + 1, so the whole prefix
   avoids the class 1 mod q), but with a doubly exponential gap exp(exp(c T^3)) per step (notes/06 Part 7).
2. *Constants.* Every exponent is far from optimal. The method needs K_N -> infinity with
   K_N^4 = o(log N), together with a density lemma at level 1 - o(1/log N) for intervals of length N^{c}.
   The proof is asymptotic. The thresholds are L = floor(log_2 N) >= 4000 for Theorem 5.7, the astronomical
   condition (L_0) of Lemma 8.2(iii) (L_0 far beyond 2^{400}), and the J-dependent threshold N_1(J) of
   Lemma 9.1.
3. *Empirical context (not used in the proof; from our exact simulations of the first 10^9 terms, with
   checkpoints to 2·10^9).* Up to N = 10^9 the number of occurrences of 3, which equals
   the number of distinct primes seen, behaves like N/(log N)^4 (it is 663,902 at N = 10^9). 3 is the most
   frequent value for every N >= 130. New values are prime with probability about 1/log of their size. The
   least missing integer at N = 10^9 is 4,719,317.
4. *Scope.* The variants of the counting rule to which the method applies, and those to which it does not,
   are discussed in a companion note (notes/08b_scope.md).

## 12. Quantitative results

This section collects effective and quantitative statements that the method yields beyond the Main Theorem.
Status markers: [Lean] machine-checked; [refereed] checked by an independent second reader; [pending] written out in
full in notes/04 §31, referee in progress.

**12.1 Localised confinement** [refereed, notes/06 Part 7; Lean: `Localised.localised_prime`, for all T >= 1]. Let T >= 3, and suppose no term equal to 3 occurs at
a time in (T, N+1]. Then every term F(t) with t in (T, N] has a prime factor <= T.
*Proof.* Let w be the divisibility-minimal value >= 2 among F(0), ..., F(t) that divides F(t). No proper
divisor > 1 of w occurred before w's first occurrence t_w, so F(t_w + 1) = 3 (Lemma 3.2). Hence t_w + 1 <= T, and
w <= t_w + 1 <= T. ∎
Consequently Sections 3-9 run inside the window (T, N] with explicit constants, which yields the tower-type
bound of Remark 11.1.

**12.2 A sieve input.** (FL) There are absolute u_0, c_0 > 0 such that every interval of length H >= T^{u_0}
contains at least c_0 H/log T integers without prime factors <= T.
*Proof.* The Fundamental Lemma with remainders |r_d| <= 1 (Halberstam-Richert, Thm 2.5) gives
#{m in I : (m, P(z)) = 1} = H V(z)(1 + O(e^{-u})) + O(z^u), uniformly in the position of I, where
V(z) = prod_{p <= z}(1 - 1/p). Fix u_1 so that the O(e^{-u_1}) term is <= 1/2, and take u_0 = u_1 + 2 and
c_0 = (1/4) inf_{z >= 2} V(z) log z > 0 (Mertens). ∎
This is the only non-elementary input of this section.
*Lean.* The elementary parts of 12.1-12.3 are machine-checked in `Localised.lean`:
- the minimal-divisor lemma (`minimal_divisor`);
- 12.1 in divisor, prime and lcm(2..T)-coprimality form (`localised_divisor`, `localised_prime`,
  `localised_not_coprime`);
- the counting form behind 12.3 (`localised_count`): if r threes occur in (T, N+1], then at most r T-rough
  integers w > T, together with the primes <= T, account for all terms in (T, N];
- the finite window statement into which (FL) is plugged (`localised_window`): with no 3 in (T, N+2], each counter
  range (D_T(v), D_N(v)] contains at most winP_{T,N}(v) T-rough integers, and at most winP + 1 if only (T, N+1]
  is 3-free.
(FL) itself is cited, not formalised.
*Lean, elementary sieve (notes/04 §32).* Replacing (FL) by Brun's pure sieve with a Rankin tail, which gives
density (log T)^{-12}/C on intervals of length T^{O(log log T)}, the same argument is machine-checked in full:
- `NT.brun_lower`;
- `many_threes`, the analogue of 12.3 with Psi(T) = T^{C (log log T)^2};
- `QP.m3_quasipoly`: m3(N) >= N^{c/(log log N)^2}, with explicit constants (EffectiveQP.lean).
This form loses one log log factor in the exponent compared with 12.3. Nothing in it is cited.

**12.3 Theorem H''** [refereed: notes/06 Part 9, notes/05 §17]. There are absolute constants C, c, T_* such that for T >= T_* and
N >= Psi(T) := max(N_F, T^{C log log T}) (N_F the explicit threshold of Theorem 8.3), the value 3 occurs more than
c T/log T times at times in (T, N+1].
*Sketch.*
- Suppose there are r <= c T/log T threes. Let w_1, ..., w_r be the values whose first occurrence is followed by
  one of them. As in 12.1, every window term has a prime factor <= T or is a multiple of some w_i. (The w_i need
  not exceed T; a w_i with a prime factor <= T gives the term such a factor.)
- So the window avoids R = {y : no prime factor <= T, no w_i | y}. Those w_i without prime factors <= T exceed T,
  so by (FL), in intervals of length >= T^{u_0+1}, R has density >= (c_0/2)/log T.
- The counter of v passes elements of R only at proper-divisor visits. This gives
  h(v) <= kappa P(v) + T^{u_0+1} with kappa ≈ (2/c_0) log T (the window analogue of Theorem 6.2).
- Hence multiplicities in the window are <= T^{u_0+1} W (kappa W)^W, W = Omega(v), and low-Omega terms are
  followed by terms <= V with log V = O(log T + K_N log(K_N log T)).
- The closing count against Theorem F (Section 8) gives a contradiction once log N >> log T · log log T.

**12.4 Growth law** [refereed lower bound (12.3); Lean upper bound; Lean lower bound with exponent c/(log log N)^2, see below]. For all N beyond an explicit absolute threshold:
    N^{c/log log N} <= m3(N) <= pi(N+1) + sqrt(N) + 1,
where m3(N) = occ_N(3). The upper bound is notes/05's Theorem D3' [Lean: `occ_three_le'`,
DensityThree.lean]. Since the successors of the 3s are 3, 4, ..., m3 + 2, every integer k occurs by time
k^{C log log k}, and the least missing integer satisfies X_f(N) >= N^{c/log log N}. The data indicate
m3(N) ≈ N/(log N)^4. The method cannot reach a power N^c, because the window recursion with kappa ≈ log T
forces multiplicities up to V^{Theta(log log T)} (notes/04 §31.9).

**12.5 Density zero of every value** (notes/05, notes/05 §12) [refereed by notes/07; Lean:
DensityAll.lean `occ_le_few'`, DensityThree.lean]. occ_N(3) <= pi(N+1) + sqrt(N) + 1 for all N, and
occ_N(v) = o(N) for every v.
With 12.4 the rate becomes explicit (notes/05's Theorem D-eff2, notes/05 §17). Every predecessor of an occurrence of v is a value whose first occurrence had
at most v - 3 occurrences of proper divisors before it (Lemma U1 below), so it has at most v - 3 prime factors
<= y, where y is the frontier. Taking y = N^{c/log log N} gives
    occ_N(v) << N (log log N)^{v-2}/log N   for each fixed v >= 3 (log y = c log N/log log N).

*Lean (rate, elementary).* `Rate.occ_rate` (DensityRate.lean, with the upper-bound sieve NT/BrunUpper.lean):
for every v >= 4 and log2 log2 N >= 40·2^33 + v + 2,
occ_N(v) <= (4·10^6 e 17^{v-3}/log 2 + 1) N (log2 log2 N + 1)^{v-1}/log2 N.
This is one log log factor weaker than D-eff2, because the machine-checked first-occurrence bound is
k^{C (log log k)^2}. Nothing is cited.

**12.6 Uniform range (Theorem U)** [refereed]. Lemma U1: occ_N(v) <= #{x : x first occurs by time N with
at most v - 3 earlier occurrences of proper divisors} + 3. Lemma U2 bounds the latter by
T_y + #{x <= N + 1 with at most v - 3 prime factors <= y}, where T_y is the time by which [1, y] has occurred.
With 12.4 (y ≈ N^{c/log log N}) and the sieve count
#{x <= X : at most B primes <= y divide x} << X sum_{j<=B}(log log y + C)^j/j!/log y + y (log X)^B (uniform for
y <= X^{1/2}; the periodic count with error prod_{p<y} p is useless at this y), this gives
max_{3 <= v <= B+3} occ_N(v) <= N (log N)^{-1+o(1)} for B = o(log log N/log log log N), and
N (log N)^{-1+c'+o(1)} at B = c' log log N/log log log N. For fixed v this is the bound of 12.5. A bound uniform in all v (needed for MathOverflow question (2)) is open
(notes/04 §31.5-31.6).

## 13. Open problems

(Adapted from notes/06 Part 13, written by notes/06.) Tags: [P] proved; [R] proved and independently
refereed; [L] Lean-checked; [N] numerical (exact computation up to the stated N); [H] heuristic/model.
Notation as in Section 12: m3(N) = occ_N(3), M_n = max_{j<n} F(j), X_f(n) = least missing integer,
D(N) = number of distinct values, S(N) = sum_{j<=N} 1/F(j).

**(O-a) Growth of the maximum (MathOverflow question (2)).**
- Known: sqrt(n-1) <= M_n (Bogdanov) and M_n <= n [P]; M_N >= (N-2)/(S(N)-2) [P, weak];
  M_n >= X_f(n) >= n^{c/log log n} [R, 12.3-12.4].
- Reductions [R, notes/04 §31.5]: M_N >= eps N infinitely often forces values d_N -> infinity with
  occ_N(d_N) >= N^{1-o(1)}; M_N = o(N) would follow from the uniform divisor-mass bound
  sup_{x <= N+1} sum_{d | x} occ_N(d) = o(N).
- Obstruction: pair injectivity (N <= D^2) is sharp for the abstract constraints. Beating the exponent 1/2 needs
  an upper bound on typical counters, i.e. on S(N), which is circular. Multiplicity bounds cannot help unless
  max occ <= N^{1/2-delta}, which is false (max occ = m3 ≈ N/(log N)^4).
- Data [N <= 1e10]: M ≈ 49 m3 ≈ N^{0.9}; M/X_f ≈ 5.3 (stationary); local exponent of M rising: 0.85, 0.90, 0.93.
- Expected [H]: M_n = n^{1-o(1)}, with M/X_f bounded.

**(O-b) Uniform multiplicity ("3 is the most frequent value").**
- Statement: occ_n(v) <= occ_n(3) for all v >= 4 and n >= 130. Weaker: max_{v>=3} occ_N(v) = o(N), or O(N/log N).
- Known: occ_N(3) <= pi(N+1) + sqrt(N) + 1 [R, L: D3']; occ_N(v) << N (log log N)^{v-2}/log N for fixed v
  [R, 12.5]; uniformity on 3 <= v <= V(N) -> infinity [R, 12.6].
- Exact reformulation [P, notes/06 8.1]: occ_N(j) = #{x : the (j-2)-th divisor event of x after time 2 is an own
  visit}. Primes contribute exactly #{primes seen >= j-2 times}, so "3 is the most frequent" is equivalent to
  #{composites with an own event at position j-2} <= #{primes seen < j-2 times} + O(sqrt N).
- Obstruction: for small v this compares hit TIMING (a 2y-landing before the y-landing); for large v the
  predecessor-poverty argument is vacuous (notes/04 §31.6 (O1)).
- Data [N]: true for all 130 <= n <= 1e9; occ(v)/occ(3) = 1, .841, .767, .719, ... stationary to ±1% over five
  decades; the top 20 values at 1e10 are exactly 3, ..., 22.
- Model [H, notes/06 2.4]: predicted c(4) = .8409, c(5) = .7653 against .8396, .7654.

**(O-c) A power law for the renewal and the frontier.**
- Statement: m3(N) >= N^c (equivalently, up to constants, X_f(N) >= N^c, and k first occurs by k^C).
- Known: N^{c/log log N} <= m3(N) <= pi(N+1) + sqrt(N) + 1 [R: 12.3; L: D3']. Gaps between 3s after time T are
  <= max(N_F, T^{C log log T}) [R: H', notes/04 §31.7]. A tower-type version is [L] (Remark 11.1).
- Obstruction (found independently in notes/04 §31.9 and notes/06 Parts 10, 12):
  - Any recursion h <= kappa P + H_0 with kappa ≈ log T permits h(2^k) = H_0 (kappa+1)^k on the T-smooth lattice, and
    a relaxed odometer attains this. That forces T^{Theta(log log T)}.
  - The predecessor side reduces the power law to (MI): few "poor composite discoveries" in a window with few 3s.
  - (MI) reduces further to the localised comparison (L2-3): #landings on d·q with q unseen is
    <= T^{O(1)} (1 + #3s in the window).
  - For d = 2 this is controlled. For d >= 3 it is circular.
  - The same "2y before y" comparison appears three times: here, in (O-b), and as the gap of the relative
    a(j) | 2a(n) in (O-e).
- Data [N]: m3 ≈ N/(log N)^4 up to 1e10; first appearance t(p) <= p (log p)^2 for every prime seen.
- Model [H, notes/06 2.6]: the parameter-free mean-field system reproduces m3 to within 1-3% over two decades.

**(O-d) Minimal values are exactly the primes.**
- Statement: every composite first occurrence has a previously seen prime factor. Equivalent [P, notes/06 11.2]:
  every 3 is preceded by a prime; m3(N) = #primes seen (up to O(1)).
- Sufficient: q(n)^2 > M_n, where q(n) is the least unseen prime; or X_f(n) > sqrt(n+1).
- Obstruction: X_f > sqrt n is "k by k^{2-eps}", stronger than (O-c). q^2 > M needs an upper bound on M relative to
  the frontier, at least as hard as (O-a).
- Data [N <= 1e9]: no failure among about 9.3M composite first occurrences; q(n)^2 > M_n at every n, with
  q^2/M ≈ 1.5 m3. Theorem 12.1 is the localised, proved form of this mechanism.

**(O-e) Open relatives.** Consider the rule a(n+1) = #{j <= n : a(j) R a(n)} for other relations R.
- a(j) | 2a(n): open. The gap is the "even-first cores" 2p, the same comparison as (L2-3) (notes/05 §15).
- Subset order on binary expansions: open. The down-sets have size up to v, and integers of low popcount are not
  dense (notes/06 6.5).
- gcd > 1: open. The count is not over a down-set.
- Settled [R]: proj_S for all S, rad, depth-k, the squarefree enumeration, the Omega-world, merge_Y, and the
  heap-ancestor tree. In the tree world no value recurs [L: `Tree.no_recurrence`], so the conclusion fails there.
  This shows that confinement is indispensable.

**(O-f) The mean-field system.**
- Statement: a rigorous analysis of the deterministic system MF1-MF5 (notes/04 §18.5; notes/06 2.6). This means
  existence and uniqueness of the attracting trajectory, the asymptotics of N/m3 (conjecturally faster than any
  fixed power of log N), and the limit profile c(v).
- Known [N/H]: no fitted parameter. Started at 1e8, the system gives m3(1e10) within 1.3%, X_f within 4%, and c(4),
  c(5) within 0.005.
- Prediction for 1e11 [H]: m3 ≈ 2.88e7 ± 3%, X_f ≈ 2.6e8, c(4) ≈ .843-.847, N/m3 ≈ 3,470. The exact run to 1e11 is
  in progress; the comparison will be added when it finishes.
