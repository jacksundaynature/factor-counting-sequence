# The value 9 occurs infinitely often in A124056

**Theorem 5.** 9 occurs infinitely often in A124056.

**Status (2026-12-24).** Hand proof, 1 AI referee (`reviews/ANS-569-a124056-nine.md`: proved). No human has checked it. **Lean** (added on 2026-12-25): `Parent.nine_infinite`, in [a384336-lagged-divisor-counting](https://github.com/jacksundaynature/a384336-lagged-divisor-counting), `lean/Landing/P9Final.lean` (with `P9Fast` to `P9Stages`). The Lean proof follows the note; the main changes of technique are these. The limit functions are limits along an ultrafilter (no Helly selection). A good point is a point where all φ_v are differentiable (instead of continuity and a density point of {u : D(u) = D(t)}), which gives estimate (1). A random prime is chosen by a uniform level of log p and then uniformly within the level (instead of probability proportional to 1/p, so Mertens' theorem is not needed). The times of a product are indexed by the sum of the levels of its primes. The proof uses Theorem 1 (7 is infinite), Lemma 2′ and Lemma 3 of `notes/09_seven_eight.md`, which have the same status. It does not use Theorem 2 (8 is infinite).

**Notation.** a(1) = 1 and a(t+1) = #{s ≤ t : a(s) | a(t)}. The notation is that of `notes/09_seven_eight.md`; Lemma 1 (inversion), Lemma 2′ and the facts (0.x) are those named there. "Note 19" is [19_seven_infinite_reading.md](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/main/notes/19_seven_infinite_reading.md) of the repository a384336-lagged-divisor-counting.

**Used later.** `notes/12_ten.md`, `notes/13_eleven.md` and `notes/14_twelve.md` prove that 10, 11 and 12 occur infinitely often. They use the limit functions and Lemma 7 of §§2–3, but not Theorem 5. Nothing here depends on it.

**What the referee saw.** OpenAI Codex read this text and found all steps proved. It called two arguments compressed and supplied the details: the estimate (1) in §2, and the case r(s) = 6 in §5. They are written out here, after the report. The status texts and the references also changed after the report; the rest of the proof did not. The pull request named below gives the same family of models for its own proof, so the referee may not be independent of the source of the method.

**Whose argument this is.** The comparison of time intervals and sizes of primes, and the forced consecutive outputs of a product of primes, come from the argument of **@Valdemar1703** that 7 occurs infinitely often in A384336 (pull request [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431); note 19 is a paper version). Claude (an AI system made by Anthropic) added the limit functions φ_v, the set D(t) of fast values, random products, and products of three primes. Any error in the adaptation is ours.

**From here on we assume that 9 is finite.** The seventh visit of a prime outputs 9, so large primes have at most 6 visits. An *emitter* is an infinite value ≥ 3 without an infinite proper divisor ≥ 3; every infinite value ≥ 3 is a multiple of an emitter, and each emitter outputs every large integer exactly once. So there are at most 6 emitters. Four of them are 3, 4, 5, 7.

## 1. Lemma N1: Z_N ≥ U_N^{1−o(1)}

Fix a large prime p₀. Let s ∈ {4, 5, 6} be its total number of visits. Let M = min(U, V), and consider large primes q ≤ M/p₀, so large that all visits of p₀q come after the last visit of p₀. If C_N(q) ≥ 3, the third visit of q outputs 5; there are at most Z + 1 such q. Let C_N(q) ≤ 2.
3 and 4 have delivered p₀q by N. Let the later of these two be the k-th visit of p₀q; so k ≥ 2. With c_j = C(q) before the j-th visit, c_j ≤ 2 for j ≤ k, and the j-th output is 2 + s + c_j + j ≠ 9.
- s = 6: the first output is 9 + c₁, so it is 10 or 11.
- s = 5: the second output is 9 + c₂, so it is 10 or 11.
- s = 4: the first output is 7 + c₁. If c₁ = 0, it is 7. If c₁ = 1, the second output is 8 + c₂ with c₂ ∈ {1, 2}, so it is 10. c₁ = 2 is impossible.

So π(M/p₀) ≤ Z + C_N(7) + C_N(10) + C_N(11) + O(1). By Lemma 1 with r = 2, π(min(C_N(v), M)) ≤ 2Z + O(1) for v = 7, 10, 11. As before this gives Z ≥ M^{1−o(1)}, and M ≥ U^{1−o(1)} by Lemma 3. ∎

## 2. Limit functions and fast values

*Bounded outputs.* Let p < q be large primes. The outputs of pq are 3 + C(p) + C(q) + C(pq). They skip an integer only when C(p) + C(q) increases, which happens at most 12 times. A prime is infinite only if it is an emitter, so at most 6 primes are infinite, and among the first 19 primes ≥ 11 at least 13 are finite. So all outputs of pq are less than 100, and pq has fewer than 100 visits. The first output of a product of three large primes is at most 3 + 18 + 300 < 400.

For T > 1 and x ∈ (0, 4], *time x* is the first n with U_n ≥ T^x. For 3 ≤ v ≤ 400 let φ_v^T(x) = log max(1, C_n(v)) / log T at n = time x. These functions are nondecreasing in x. By Helly's theorem there is a sequence T → ∞ along which φ_v^T(x) → φ_v(x) for every v ≤ 400 and all x outside a countable set, with φ_v nondecreasing. All T below are in this sequence. By Lemma 2′, φ_v(x) ≤ x. By Lemma 3 and §1, φ_3(x) = φ_4(x) = φ_5(x) = x.

At a point t, v is *fast* if φ_v(t) = t and *slow* if φ_v(t) < t. Let **D(t)** be the set of the fast v ≤ 400 that have no fast proper divisor ≥ 3. So 3, 4, 5 ∈ D(t), every fast v is a multiple of an element of D(t), and the elements of D(t) other than 3, 4, 5 are not multiples of 3, 4 or 5. Let r(t) = |D(t)|.

Call t ∈ (0, 4) *good* if all φ_v are continuous at t and t is a density point of {u : D(u) = D(t)}. Almost every t is good. For a good t there is c > 0 such that for every κ > 0 and all sufficiently small ρ > 0 the following holds on [t − ρ, t + ρ]:

    φ_v(u) ≤ t − c for all slow v (slow at t),    φ_v(u) ≥ u − κρ for all v ∈ D(t).                          (1)

*Proof of (1).* The finitely many numbers t − φ_v(t), for v slow at t, have a positive minimum. By continuity at t, the first part holds with, for example, half of this minimum as c, if ρ is small. For the second part let E = {u : D(u) = D(t)}. As t is a density point of E, the part of [t − 2ρ, t + 2ρ] outside E has measure o(ρ) as ρ → 0, so it is less than κρ for small ρ.
Hence for every u ∈ [t − ρ, t + ρ] the interval [u − κρ, u] contains a point u₀ of E. (We may assume κ < 1, so this interval lies in [t − 2ρ, t + 2ρ].) For v ∈ D(t) we get φ_v(u) ≥ φ_v(u₀) = u₀ ≥ u − κρ. ∎

## 3. Random products

Let t be good, let k ∈ {1, 2, 3}, and let b₁, …, b_k > 0 be different numbers with sum t. For small ρ choose independent random primes p₁, …, p_k: p_i has log p_i / log T in W_i = (b_i − ρ/6, b_i + ρ/6), and is chosen with probability proportional to 1/p. We take ρ so small that the windows W_i are disjoint; so P = p₁⋯p_k determines the p_i. By Mertens' theorem,
- the probability that log p_i/log T is in a given subinterval of W_i of length ℓ is at most 6ℓ/ρ + o(1);
- a given product P = p₁⋯p_k has probability at most K/P, where K does not depend on T.

Let P = T^S; so |S − t| < ρ/2. Let η = 4κρ. Take a grid of points x_j with spacing η at which the φ_v^T converge. If x_j ≤ S < x_{j+1}, let J = J(P) be the set of positions n with time x_{j−1} < n ≤ time x_{j+2}.

**Lemma 7.** Except for an event of probability O(κ) + o(1) as T → ∞, where O(κ) does not depend on ρ:
- (a) P has no visit up to time x_{j−1};
- (b) every v ∈ D(t) outputs P at a position in J, so P has at least r(t) visits in J;
- (c) no proper divisor > 1 of P has a visit in J;
- (d) every output of a visit of P in J that is ≤ 400 is a multiple of an element of D(t), and it is not 9.

*Proof.* (a) The first output of P is less than 400. By Lemma 2′ at most T^{x_{j−1}+o(1)} products have a visit up to time x_{j−1}. Each P in question has probability at most K·T^{−x_j}. The sum is T^{−η+o(1)}; there are finitely many j.

(b) Let v ∈ D(t) and N = time x_{j+2}. By (1), C_N(v) ≥ T^{x_{j+2}−2κρ} = T^{x_{j+1}+2κρ}, which exceeds P by a power of T. From one visit of v to the next the output grows by 1 plus the number of visits of proper divisors of v in between. So all integers up to C_N(v) − 1, except at most P_N(v) + O(1), are outputs of v at positions ≤ N. The proper divisors ≥ 3 of v are slow, so by (1) P_N(v) ≤ T^{t−c+o(1)}. Since P ≥ T^{t−ρ}, the probability that P is an exception is at most T^{ρ−c+o(1)} → 0 for ρ < c. By (a) the position is in J. Different v give different positions.

(c) Let Q be a proper divisor > 1 of P; it is one prime or a product of two. It has fewer than 100 visits in its lifetime. Fix the primes in Q. Then there are at most 300 values of j for which J contains a visit of Q, and S must be in one of these cells of length η. As another prime of P is still random, this has probability at most 300·6η/ρ + o(1) = 7200κ + o(1).

(d) If v ≤ 400 is slow, at most C_N(v) + 1 ≤ T^{t−c+o(1)} products P output v by time N = time x_{j+2}. As in (b) this has probability o(1). So the output is fast, hence a multiple of an element of D(t). Large numbers do not output 9. ∎

*Consequences.* Suppose (a)–(d) hold. By (c) the first r(t) visits of P in J have the consecutive outputs

    y, y + 1, …, y + r(t) − 1,   y = 3 + Σ C_n(Q),   n = time x_{j−1},                                          (2)

where Q runs over the proper divisors > 1 of P. (All primes are odd, so only 1 contributes the constant 3.) If y + r(t) − 1 ≤ 400, all these numbers are multiples of elements of D(t) and none is 9. Call such a sequence of r(t) consecutive numbers *admissible for D(t)*.

For k = 1 the lemma says: *a random prime of size near a good t has at least r(t) visits up to time t + ρ.* So r(t) ≤ 6. For k = 2 it says that a random pair of size near a good t has at least r(t) visits up to time t + ρ.

Also, if 7 is slow at s and φ_7(s) < b < s, then for small ρ and large T, 7 has not yet output a prime p of size near b by time s + ρ, because C(7) is still smaller than p by a power of T. As 7 is infinite, it does this later. **So C(p) ≤ 5 up to time s + ρ.** In particular, r(s) ≤ 5 if 7 ∉ D(s), and **r(s) = 6 implies 7 ∈ D(s)**.

## 4. Pairs: r(t) ≥ 5 almost everywhere

Let r₀ be the smallest value that r(t) takes on a set of positive measure in (0, 4). Let s be good with r(s) = r₀. For almost all b₁ ∈ (0, s/2), both b₁ and b₂ = s − b₁ are good with r(b₁), r(b₂) ≥ r₀. We choose such a b₁; if 7 is slow at s, we also require b₂ > φ_7(s). Apply Lemma 7 at s with k = 2, and at b₁ and b₂ with k = 1. For small κ, then small ρ, then large T, all the events have together positive probability. So there is a pair P = pq for which (2) holds, with y = 3 + σ and σ = C_n(p) + C_n(q),

    2r₀ ≤ σ ≤ 12,   and σ ≤ 11 if 7 ∉ D(s).

- *r₀ = 3.* D(s) = {3, 4, 5}. The numbers 9, 11, 13, 14, 17 are not allowed. Three consecutive numbers starting in [9, 15] always contain one of them.
- *r₀ = 4.* D(s) = {3, 4, 5, g}. The four numbers start in [11, 15]. If they start at 11, 12 or 13, they contain 13 and 14. If they start at 14, they contain 14 and 17. No g ≥ 7 divides both. If they start at 15, they contain 17, so g = 17 and 7 ∉ D(s). But the start 15 means σ = 12, a contradiction.

So **r₀ ≥ 5**, and r(t) ∈ {5, 6} for almost all t.

## 5. Pairs again: D(s)

Let s be any good point with r(s) ∈ {5, 6}. Choose b₁, b₂ as in §4, with r(b₁), r(b₂) ≥ 5. So 10 ≤ σ ≤ 12.

- *r(s) = 5,* D(s) = {3, 4, 5, g, h}. Start 13: 13, 14 and 17 would need three different elements besides 3, 4, 5. Start 15: 17 and 19 are needed, so 7 ∉ D(s); but σ = 12, a contradiction. So the start is 14, and 14 and 17 are needed: D(s) = {3, 4, 5, 7, 17} or {3, 4, 5, 14, 17}.
- *r(s) = 6.* Then 7 ∈ D(s). Here we choose b₂ with s − c < b₂ < s, where c is the constant of (1) at s, and we show that before the visits of P in J the larger prime q has been output by all six elements of D(s), except for an event of probability o(1).
  Let z ∈ (s − 2ρ, s − ρ) be a point at which the φ_v^T converge, and N = time z. For small ρ, every v ∈ D(s) has a count C_N(v) that exceeds q by a power of T. As in the proof of Lemma 7 (b), v has output all integers up to C_N(v) − 1 by N, except at most T^{s−c+o(1)} of them. Since q ≥ T^{b₂−ρ/6} and s − c < b₂, the probability that q is an exception for some v is at most T^{s−c−b₂+ρ/6+o(1)} = o(1), if ρ is small.
  So C_n(q) = 6, and σ ≥ 11 since C_n(p) ≥ 5. The start is 14 or 15, and 17 and 19 are needed. So D(s) = {3, 4, 5, 7, 17, 19}. (Without this step, σ = 10 with D(s) = {3, 4, 5, 7, 13, 17} would remain.)

In both cases 17 is fast, so **17 is infinite**. So the emitters are 3, 4, 5, 7, 17 and at most one more, e.

**Pairs have at most 8 visits.** Let pq be a pair of large primes such that p and q both have at least 5 visits before the first visit of pq. We claim that pq has at most 8 visits. The j-th output is 2 + σ_j + j with 10 ≤ σ_1 ≤ σ_2 ≤ … ≤ 12, and every output is a multiple of one of 3, 4, 5, 7, 17, e and is not 9. If there were a ninth visit, its output would be at least 21.
- Suppose the first output is ≥ 15, that is σ_1 = 12. The outputs are consecutive, and the ninth is 23. So 19, 22 and 23 occur. No single e divides two of these.
- Suppose the first output is 14 (σ_1 = 11). Of the outputs up to the ninth, at most one integer is skipped. The ninth is 22 or 23. If it is 22, nothing is skipped, and 19 and 22 occur. If it is 23, 23 occurs and at least one of 19 and 22. No single e divides both.
- Suppose the first output is 13 (σ_1 = 10). Then e = 13. At most two integers are skipped, and the ninth output is 21, 22 or 23. It is not 22 or 23, so it is 21 and nothing is skipped. Then 19 occurs, a contradiction.

## 6. Three primes

Let s be good with r(s) ∈ {5, 6}. For almost all (b₁, b₂, b₃) with positive entries and sum s, the numbers b_i are different, all b_i and all b_i + b_j are good, and r is at least 5 at all of them. We fix such a triple and apply Lemma 7 at s with k = 3, at the three points b_i + b_j with k = 2, and at the three points b_i with k = 1. For small κ, then small ρ, then large T, all these events have together positive probability. So there is a product P = p₁p₂p₃ with (2) such that
- each p_i has 5 or 6 visits by time s − 2ρ;
- each p_ip_j has at least 5 visits by time s − 2ρ. Its first visit comes after each of its primes has 5 visits, by (a) and because b_i, b_j < b_i + b_j. So by §5 it has at most 8.

So (2) gives r(s) consecutive admissible numbers that start at

    y = 3 + Σ C(p_i) + Σ C(p_ip_j),   33 = 3 + 15 + 15 ≤ y ≤ 3 + 18 + 24 = 45.

All elements of D(s) are in {3, 4, 5, 7, 14, 17, 19}. So 37, 41, 43, 46 and 47 are not admissible. (46 = 2·23.) Also r(s) ≥ 5.
- If y ≤ 37, the numbers y, …, y + 4 contain 37.
- If 38 ≤ y ≤ 41, they contain 41.
- If y = 42 or 43, they contain 43.
- If y = 44 or 45, they contain 46.

This is a contradiction. So 9 is infinite. ∎

## 7. Computation (not used in the proof)

`python3 compute/check_a124056_nine.py` prints the finite case lists of §§4–6 (under a second): the possible D(s) with their σ, the greatest number of visits of a pair, and the starts for three primes. The referee checked the lists of §§1 and 4–6 with a separate program.

The proof gives no rate and no explicit position. In the first 10⁶ terms 9 occurs 2206 times (`notes/09_seven_eight.md`, §7).

## 8. Where an error would matter most

1. Lemma 7 (c): the 300 bad cells depend on Q but not on the remaining prime. This needs a bound for the number of visits of Q that does not depend on T.
2. Lemma 7 (b) for a composite v ∈ D(t), for example 14 when 7 is slow: the integers skipped by v are bounded by the counts of its slow divisors.
3. The order of choices: first κ, then ρ (depending on the finitely many good points used), then T.
4. §4: the minimal value r₀ is used to have r(b₁), r(b₂) ≥ r(s).
5. "7 slow implies C(p) ≤ 5" uses Theorem 1.
6. §5: 17 fast at one s implies that 17 is infinite. The bound 8 for pairs uses it, together with "at most 6 emitters".
