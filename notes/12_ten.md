# The value 10 occurs infinitely often in A124056

**Theorem 6.** 10 occurs infinitely often in A124056.

**Status (2026-12-24).** Hand proof, 1 AI referee in two rounds. The first report (`reviews/ANS-585-a124056-ten.md`) found a gap in the first version and gave a repair; the second (`reviews/ANS-589-a124056-ten-confirm.md`) checked the repaired text and found Theorem 6 proved. There is no Lean proof, and no human has checked it. The proof uses Theorem 1 (7 is infinite), Lemma 1, Lemma 2′ and Lemma 3 of `notes/09_seven_eight.md`, and the limit functions and Lemma 7 of `notes/11_nine.md`, which have the status given there (hand proofs, 1 AI referee each). It does not use that 8 or 9 is infinite.

**What the referee saw.** OpenAI Codex read the first version of this note (`reviews/ANS-585`). It found one main gap. In case A₅ of §4 the counts of the three primes were bounded with Proposition 1, applied to pairs with further independent primes; but Proposition 1 gives these counts at the start of the intervals of those pairs, and these intervals need not come after the start of the interval of the triple. The referee's repair, made in §4, asks in addition that the auxiliary pairs be slightly larger than T^s and the triple slightly smaller, so that the intervals come in the right order; this event has positive probability. The referee also asked for a justification of the choice of b₃ (now in §4) and for an explicit bound showing that the values up to 200 suffice (now in §2), and gave hand proofs for two finite checks that the first version left to the program (Step 3 of Lemma Z, now with s = 8 included, and the bound 20 in case A₆). All these changes follow the report. Codex then read the revised text (`reviews/ANS-589`) and found all of these changes correct and the theorem proved; this second report is a check of the changes, not a new review of the parts that had not changed. After it only the status texts and references were changed. The same referee gave the repair and checked it. The pull request named below gives the same family of models for its own proof, so the referee may not be independent of the source of the method.

**Notation.** a(1) = 1 and a(t+1) = #{s ≤ t : a(s) | a(t)}. The notation is that of `notes/09_seven_eight.md` and `notes/11_nine.md`: visits, outputs, C_N, U, V, Z, P_N(x) (the sum of C_N(d) over the proper divisors d of x), Lemma 1 (inversion), Lemma 2′, the facts (0.x), emitters, time x, φ_v, fast and slow values, D(t), good points, (1), random products and Lemma 7. The letters p, q denote primes.

**Whose argument this is.** The comparison of time intervals and sizes of primes, and the forced consecutive outputs of a product of primes, come from the argument of **@Valdemar1703** that 7 occurs infinitely often in A384336 (pull request [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431)). Claude (an AI system made by Anthropic) added the limit functions, fast values and random products in `notes/11_nine.md`. Here Claude added Lemma Z, Lemma N (§2) and the case analysis of §§3–4. Any error is ours.

**From here on we assume that 10 is finite.** The j-th visit of a prime outputs j + 2, so the eighth visit outputs 10. Hence large primes have at most **7** visits. Every emitter outputs every large integer exactly once, so there are at most 7 emitters. Four of them are 3, 4, 5, 7 (Theorem 1 of note 09 for 7). A fast prime is infinite, hence an emitter.

## 1. Lemma Z: Z_N ≥ U_N^{1−o(1)}

**Lemma Z.** Suppose that some large prime p₀ has exactly s visits in total, with 4 ≤ s ≤ 8. Then Z_N ≥ U_N^{1−o(1)}. In particular this holds if 10 is finite, since then every large prime has between 4 and 7 visits (3, 4, 5, 7 deliver it).

*Proof.* *Step 1 (values that are not multiples of 3 or 4).* Let M = min(U, V) and let 𝒱 be the set of v with 5 ≤ v ≤ 30 that are not multiples of 3 or 4. We claim: either Z ≥ M^{1−o(1)}, or C_N(v) ≤ Z^{1+o(1)} for all v ∈ 𝒱. Suppose some v ∈ 𝒱 has C_N(v) ≥ M, and take the least such v. Its proper divisors d ≥ 3 are again in 𝒱 (a divisor of v is not a multiple of 3 or 4), so C_N(d) < M. Lemma 1 with r = 2 gives π(min(C_N(d), M)) ≤ Z + P_N(d) + 4 for every d ∈ 𝒱. By induction on d, starting from the d whose proper divisors are only 1 and 2, every proper divisor d ≥ 3 of v has C_N(d) ≤ Z^{1+o(1)}, by (0.7). So P_N(v) ≤ Z^{1+o(1)}, and Lemma 1 for v gives π(M) ≤ Z^{1+o(1)}, so Z ≥ M^{1−o(1)}. If no v ∈ 𝒱 has C_N(v) ≥ M, the same induction gives C_N(v) ≤ Z^{1+o(1)} for all v ∈ 𝒱.

*Step 2 (histories of p₀q).* Consider large primes q ≤ M/p₀, so large that all visits of p₀q come after the last visit of p₀. If C_N(q) ≥ 3, the third visit of q outputs 5; there are at most Z + 1 such q. Let C_N(q) ≤ 2. Since p₀q ≤ min(U, V), 3 and 4 have delivered p₀q by N. Each of them delivers q before p₀q, because it delivers integers in increasing order. So at each of these two visits of p₀q, c ≥ 1, where c_j is the value of C(q) just before the j-th visit of p₀q. At the later of the two, say the k-th visit, c_k = 2. The j-th visit outputs 3 + s + c_j + (j − 1) = 2 + s + c_j + j. So (c_1, …, c_k) is nondecreasing with values in {0, 1, 2}, at least two entries are ≥ 1, c_k = 2, and no output is 10 (large values do not output 10).

*Step 3 (a forced output).* For 4 ≤ s ≤ 8, every such sequence has an output in 𝒱, that is, an output that is not a multiple of 3 or 4. *Proof.* Suppose that all outputs y_j = 2 + s + j + c_j are multiples of 3 or 4. Each value named below as excluded is in 𝒱.
- s = 4: y₁ = 7 + c₁, so c₁ ≥ 1. If c₁ = 1, then y₁ = 8 and y₂ = 8 + c₂ with c₂ ≥ 1; 10 is excluded, so c₂ = 1, and then y₃ = 9 + c₃ ∈ {10, 11}. If c₁ = 2, then y₂ = 10.
- s = 5: y₁ = 8 + c₁ ≠ 10, so c₁ ≤ 1. If c₁ = 1, then y₂ = 9 + c₂ ∈ {10, 11}. If c₁ = 0, then y₂ = 9 + c₂ forces c₂ = 0, y₃ = 10 + c₃ forces c₃ = 2 (output 12), and y₄ = 13. So the only sequence without an output in 𝒱 is c = (0, 0, 2), which has only one entry ≥ 1.
- s = 6: y₁ = 9 + c₁ forces c₁ = 0, y₂ = 10 + c₂ forces c₂ = 2 (output 12), and y₃ = 13. The only sequence is (0, 2), with one entry ≥ 1.
- s = 7: y₁ = 10 + c₁ forces c₁ = 2 (output 12), and y₂ = 13.
- s = 8: y₁ = 11 + c₁ forces c₁ = 1 (output 12), and y₂ ∈ {13, 14}.

So no sequence with c_k = 2 and at least two entries ≥ 1 avoids 𝒱. (`compute/check_a124056_ten.py`, part (a), repeats this by enumeration.) The output is at most 2 + 8 + 2 + 12 < 30.

So π(M/p₀) ≤ Z + 1 + Σ_{v∈𝒱} (C_N(v) + 1) + O(1). By Step 1, either Z ≥ M^{1−o(1)} directly, or the right side is at most Z^{1+o(1)}, and then (0.7) gives Z ≥ M^{1−o(1)} since p₀ is fixed. Finally M ≥ U^{1−o(1)} by Lemma 3. ∎

*Remark.* For s = 9 the check fails: c = (0, 2, 2) gives the outputs 12, 15, 16. So Lemma Z does not cover the case that 12 is finite. It does cover the case that 11 is finite (s ≤ 8); this is not used here.

## 2. Limit functions, and three facts at a good point

We use §§2–3 of `notes/11_nine.md` with these changes: the family of values is 3 ≤ v ≤ 200; "not 9" becomes "not 10"; k ≤ 3 primes in a random product. By Lemmas 3 and Z, φ_3(x) = φ_4(x) = φ_5(x) = x. So 3, 4, 5 ∈ D(t) at every good t, and the other elements of D(t) are not multiples of 3, 4 or 5. Lemma 7 needs a bound, independent of T, for the number of visits of a product of two large primes, and the family v ≤ 200 must contain the first outputs of products of three large primes. *Bound.* The integers in [3, 61] that are not multiples of 3, 4, 5 or 7 are the twenty numbers 11, 13, 17, 19, 22, 23, 26, 29, 31, 34, 37, 38, 41, 43, 46, 47, 53, 58, 59, 61. Besides 3, 4, 5, 7 there are at most three emitters, and an infinite one of these twenty numbers is a multiple of one of them. Such an emitter e is at least 11, and among the twenty numbers it divides at most e and 2e (3e, 4e, 5e are excluded, and 6e > 61). So at most six of the twenty are infinite, and with 10 there are at least fifteen finite values in [3, 61]. Let p < q be large primes. The j-th visit of pq outputs y_j = 2 + j + σ_j with σ_j = C(p) + C(q) ≤ 14 (j = 1, 2, …), and the outputs increase, so exactly σ_j of the integers in [3, y_j] are not among the first j outputs. By (0.4) large values do not output a finite value in [3, 61]. If y_j ≥ 61, these fifteen values would all be missing, but σ_j ≤ 14. So every output of pq is at most 60, and pq has at most 58 visits. The first output of a product of three large primes is then at most 3 + 3·7 + 3·58 = 198 < 200. With this, Lemma 7 holds with the same proof. Its consequence (2) there reads: if (a)–(d) hold, the first r(t) visits of P in J have the consecutive outputs y, …, y + r(t) − 1, with y = 3 + Σ C_n(Q) over the proper divisors Q > 1 of P. If y + r(t) − 1 ≤ 200, they are multiples of elements of D(t), and none is 10. We call such a sequence *admissible for D(t)*.

Let s be a good point and c the constant of (1) at s. For a random prime or pair Q as in §3 of note 11 we say that Q is *near* s if its size exponent is in (s − c/2, s), and *small* if it is less than c/2. Let k(s) be the number of emitters in D(s), and let r = r(s).

**Lemma P (emitters).** If d ∈ D(s) is an emitter and m ≤ T^{s−3ρ} is a large integer, then for large T, d has output m before J. So every prime or pair of size exponent less than s − 3ρ has at least k(s) visits before J.

*Proof.* Let z be a grid point in [s − ρ, s − 3ρ/4]; for small κ it lies before J. By (1), φ_d(z) ≥ z − κρ, so at time z, C(d) ≥ T^{s−2ρ−o(1)}, which exceeds m + K_d for large T. The outputs of an emitter increase by exactly 1 from some visit on, so d has output every large integer up to C(d) − K_d by time z. Different values output m at different positions. ∎

**Lemma N (near objects).** Let Q be a random prime or pair near s. Except for an event of probability o(1):
- (i) every v ∈ D(s) has output Q before J, so C(Q) ≥ r(s) at the start of J;
- (ii) every output ≤ 200 of a visit of Q at a position up to time s + ρ is fast at s, hence admissible for D(s).

*Proof.* (i) is the argument of §5 of note 11 (case r(s) = 6), which uses only that Q is near s: a value v ∈ D(s) outputs all integers up to C(v) − 1 except at most T^{s−c+o(1)}, and Q ≥ T^{s−c/2−ρ}. (ii) If v ≤ 200 is slow at s, then by (0.6) at most C(v) + 1 ≤ T^{s−c+o(1)} different values have a visit up to time s + ρ with output v, while a given Q has probability at most K/Q ≤ K·T^{−(s−c/2−ρ)}. For ρ < c/4 the sum tends to 0. ∎

In particular, by (ii): **if 7 is slow at s, a prime near s has at most 4 visits before J,** because its fifth visit outputs 7.

**Lemma K.** r(s) + #(emitters that are slow at s) ≤ 7, and a prime near s has at most 7 − #(slow emitters) visits before J.

*Proof.* Let e be an emitter that is slow at s. By (1), C(e) ≤ T^{s−c+o(1)} up to time s + ρ, so e has not output a prime p near s by then; as e is infinite, it outputs p later. Lemma 7 at s with k = 1 gives a prime p near s with at least r(s) visits in J, and each slow emitter adds one later visit; p has at most 7. The second statement follows in the same way. ∎

## 3. Pairs: D(s) at every good point

**Proposition 1.** At every good s, either D(s) = A₅ := {3, 4, 5, 7, 17}, or D(s) = A₆ := {3, 4, 5, 7, 17, 19}. For a random pair pq with p small and q near s, except for an event of probability O(κ) + o(1), σ = C(p) + C(q) at the start of J is 11 in the first case and 12 or 13 in the second.

*Proof.* Apply Lemma 7 at s with k = 2, b₁ < c/2 and b₂ = s − b₁, together with Lemma N for q and Lemma P for p. With positive probability we get a pair with r consecutive admissible outputs starting at y = 3 + σ, where C(p) ∈ [k, 7], C(q) ∈ [r, min(7, h)], and h = 4 if 7 ∉ D(s), h = 7 otherwise. So k + r ≤ σ ≤ 7 + min(7, h). Here k ≥ 3, and k counts 3, 4, 5 and every prime element of D(s). Elements of D(s) larger than 23 divide none of the numbers below; they only increase r.

- *7 ∉ D(s).* Then r ≤ C(q) ≤ 4.
  - r = 3, D(s) = {3, 4, 5}: 9 ≤ y ≤ 14. The numbers 10, 11, 13, 14 are not admissible, and every three consecutive numbers starting in [9, 14] contain one of them.
  - r = 4, D(s) = {3, 4, 5, g}: C(q) = 4, so 10 ≤ y ≤ 14. A run starting at 10 contains 10. Every run of four starting in [11, 14] contains two of 11, 13, 14, 17, which are not multiples of 3, 4 or 5 and are pairwise coprime; g cannot divide both.
- *7 ∈ D(s).* Then k ≥ 4 and 3 + k + r ≤ y ≤ 17.
  - r = 4, D(s) = {3, 4, 5, 7}: 11 ≤ y ≤ 17. Not admissible: 10, 11, 13, 17, 19. Every run of four starting in [11, 17] contains one of them.
  - r = 5, D(s) = {3, 4, 5, 7, g}: 12 ≤ y ≤ 17. Not admissible for {3, 4, 5, 7}: 13, 17, 19. The runs of five starting at 13, 15, 16, 17 contain two of them. The run starting at 12 needs g = 13; the run starting at 14 needs g = 17. In both cases g is a fast prime, so k = 5, σ ≥ 10 and y ≥ 13. So **g = 17 and σ = 11**.
  - r = 6, D(s) = {3, 4, 5, 7, g, h}: 13 ≤ y ≤ 17. Not admissible for {3, 4, 5, 7}: 13, 17, 19, 22. The run starting at 13 needs {g, h} = {13, 17}, and the runs starting at 14, 15, 16 need {g, h} = {17, 19}; the run starting at 17 contains 17, 19, 22. With two fast primes, k = 6 and σ ≥ 12, so y ≥ 15. So **D(s) = A₆ and σ ∈ {12, 13}**.
  - r = 7: by Lemma K no emitter is slow. A composite element of D(s) that is not an emitter would have an infinite proper divisor ≥ 3, which is a multiple of an emitter not in D(s), hence of a slow emitter. So all elements of D(s) are emitters, k = 7 and σ ≥ 14, y = 17. The run 17, …, 23 contains 17, 19, 22, 23, which need four different elements besides 3, 4, 5, 7. This is a contradiction.

The program `compute/check_a124056_ten.py`, part (b), repeats this list. ∎

**Consequence.** 7 and 17 are in D(x) at every good x, so φ_7(x) = φ_17(x) = x for almost every x, and, since these functions are nondecreasing and at most x, for every x. Hence **3, 4, 5, 7, 17 are fast everywhere**; they are emitters. In particular, when a pair p_ip_j is visited for the first time, which is after time (b_i + b_j) − ρ by Lemma 7 (a) applied at the good point b_i + b_j to the pair itself (finitely many further applications of Lemma 7), these five values have delivered both primes, so **σ ≥ 10 at every visit of a pair** that we consider. Also |E| ≤ 7, so besides 3, 4, 5, 7, 17 there are at most two emitters.

## 4. Three primes

**Case D(s) = A₆.** Apply Lemma 7 at s with k = 3 and three different sizes b₁, b₂, b₃ with sum s, such that all b_i and b_i + b_j are good, and Lemma 7 (a) at the three points b_i + b_j to the pairs. By Lemma P (all six elements of A₆ are emitters, as 19 is a fast prime), each prime and each pair has at least 6 visits at the start of J. By the Consequence, every pair has 10 ≤ σ₁ ≤ σ₂ ≤ … ≤ 14 at its visits. Its outputs are infinite values (by (0.4)), so multiples of elements of E = A₆ ∪ {e}, where e is a possible further emitter, and they are not 10. Such a pair has at most 20 visits. *Proof.* Suppose it has 21. Its outputs are y_j = 2 + j + σ_j, and between the first and the last output exactly σ₂₁ − σ₁ integers are skipped. None of 22, 23, 26, 29, 31, 37 is a multiple of an element of A₆, and no integer ≥ 3 divides two of them. If σ₁ ≥ 11, the first output is at most 17 and the last at least 34, so the five numbers 22, 23, 26, 29, 31 lie between them; e covers at most one, so at least four are skipped, but σ₂₁ − σ₁ ≤ 3. If σ₁ = 10, the first output is 13, so e = 13; then 22, 23, 29, 31 must be skipped, so σ₂₁ = 14 and the last output is 37, which is not admissible. (Part (c) of the program finds the same bound.) So

    y = 3 + Σ C(p_i) + Σ C(p_ip_j) ∈ [3 + 18 + 18, 3 + 21 + 60] = [39, 84].

There is no run of six consecutive numbers in [39, 89] that are all multiples of elements of A₆: the primes 41, 47, 53, 59, 61, 67, 73, 79, 83, 89 are not, and consecutive ones differ by at most 6, so each interval [y, y + 5] with 39 ≤ y ≤ 84 contains one of them. This is a contradiction.

**Case D(s) = A₅.** *Choice of the sizes.* For a good point t let c(t) be the minimum of t/4 and of one quarter of the numbers t − φ_v(t), for the v ≤ 200 that are slow at t (c(t) = t/4 if there are none). By continuity at t, c(t) can serve as the constant of (1) at t, and c is measurable and positive on the good points. The sets H_j = {t good : c(t) > 1/j} cover the good points, so almost every good point is a density point of some H_j that contains it. We use c = c(s) as the constant of (1) at s. Choose b₂ < c/4 with this property for some j, such that b₂ and s − b₂ are good. Points β of H_j come arbitrarily close to b₂ from the right, in a set of positive measure. Choose such a β with 0 < b₃ := β − b₂ < min(b₂, 1/(2j)), such that also b₃, s − β and s − b₃ are good (this removes only null sets). Then b₃ < c(β)/2. Put b₁ = s − β. So p₁ is near s, p₂ and p₃ are small, the pairs p₁p₂ and p₁p₃ are near s, and the pair p₂p₃ has size β, with p₂ near β and p₃ small with respect to β.

*The order in time.* Let q₁, q₂, q₃ be further independent random primes of the sizes s − b₁ = β (small), s − b₂ and s − b₃ (near s), chosen in the same way. Write δ_i = log p_i / log T − b_i and ε_i = log q_i / log T − (s − b_i). We ask in addition that −ρ/8 < δ_i < −ρ/12 and ρ/12 < ε_i < ρ/8 for i = 1, 2, 3. By Mertens' theorem and independence this has probability at least a constant θ > 0, for large T, and θ does not depend on ρ. Then P = p₁p₂p₃ has size exponent at most s − ρ/4, and each auxiliary pair p_iq_i has size exponent at least s − ρ/24. The interval J of a product of size exponent S lies between time S − 2η and time S + 2η, with η = 4κρ. So for small κ every interval J(p_iq_i) begins after J(P) ends, and J(p₂p₃), at β, ends before J(P) begins.

We apply Lemma 7 at s with k = 3 to P, Lemma 7 at β with k = 2 to p₂p₃, Lemma 7 (a) at the good points s − b₃ and s − b₂ to the pairs p₁p₂ and p₁p₃, Proposition 1 at s to the pairs (p₂, q₂), (p₃, q₃) and (q₁, p₁), and Proposition 1 at β to the pair (p₃, p₂). Each of these fails with probability O(κ) + o(1). We choose κ so small that the sum of these failure probabilities is less than θ, then ρ small, then T large. Then all of them hold together with the conditions on δ_i and ε_i, with positive probability. Let n be the start of J(P); all counts are at n unless said otherwise.

- *Primes.* Each p_i has at least 5 visits (Lemma P). At the start of J(p_iq_i), which is later than n, Proposition 1 gives C(p_i) + C(q_i) = 11 (for i = 1 the pair is (q₁, p₁)), and there C(q_i) ≥ 5 by Lemma P, as J(p_iq_i) begins after time s − 3ρ/4. So C(p_i) ≤ 6 there, and since counts do not decrease, C_n(p_i) ≤ 6. Hence C_n(p₁), C_n(p₂), C_n(p₃) ∈ {5, 6}.
- *The pairs p₁p₂ and p₁p₃ (near s).* Their first visits come after the five fast emitters have delivered both factors (Lemma 7 (a) at their own size), so σ ≥ 10 at all their visits, and σ ≤ C_n(p₁) + C_n(p_i) ≤ 12 at the visits up to n. By Lemma N (ii), every output of these visits is admissible for A₅. The first sum is not 10, which would give the output 13. If it is 12, the outputs are consecutive from 15 and stop before 19. If it is 11, at most one integer is skipped, and an eighth output would be 21 without a skip, so that 19 was an output, or 22; neither is admissible. So each has at most 7 visits by n (the sequence 14, 15, 16, 17, 18, 20, 21 is admissible), and at least 5 (Lemma P).
- *The pair p₂p₃.* It has at least 5 visits (Lemma P). By Proposition 1 at β, its first r(β) visits have consecutive outputs starting at 3 + σ_β, where either σ_β = 11 and r(β) = 5, or σ_β ∈ {12, 13} and r(β) = 6. Since J(p₂p₃) ends before n, σ_β ≤ C_n(p₂) + C_n(p₃) ≤ 12; so σ_β = 13 does not occur. Later visits up to n also have σ ≤ 12. So its outputs are consecutive integers starting at 14 with at most one skipped, or starting at 15 with none skipped. Its outputs are infinite values (by (0.4)), so multiples of elements of A₅ ∪ F, where F is the set of the at most two further emitters. If it had 13 visits by n, its outputs would contain at least three of 19, 22, 23, 26. None of these is a multiple of 3, 4, 5, 7 or 17, and no integer ≥ 3 divides two of them, so F would need three elements. So it has at most 12 visits by n (part (c) of the program finds at most 11).

So y = 3 + Σ C_n(p_i) + Σ C_n(p_ip_j) ∈ [3 + 15 + 15, 3 + 18 + 7 + 7 + 12] = [33, 47]. Every run of five consecutive numbers starting in [33, 47] contains one of 37, 41, 43, 47, which are not multiples of 3, 4, 5, 7 or 17. (The admissible runs 32, …, 36 and 48, …, 52 start just outside this range.) This is a contradiction.

So 10 is infinite. ∎

## 5. Computation (not used in the proof)

`python3 compute/check_a124056_ten.py` (well under a second) prints: (a) for s = 4, …, 8, the number of histories of Lemma Z without an output in 𝒱 (zero); (b) the sets D(s) and sums σ that pass the conditions of Proposition 1, with further elements up to 23 and any number of larger ones (only A₅ with σ = 11 and A₆ with σ ∈ {12, 13}); (c) the bounds for pairs used in §4 (7 for near pairs in case A₅; at most 11 for the small pair in case A₅, over all F with |F| ≤ 2 and elements up to 200; at most 20 in case A₆) and the admissible runs in the ranges used (none). The proof does not need these lists: each is also checked by hand in §§1, 3 and 4. The referee checked the lists with a separate program.

The proof gives no rate. In the first 10⁶ terms 10 occurs 2117 times (`notes/09_seven_eight.md`, §7).

## 6. Where an error would matter most

1. Lemma Z, Step 2: both deliveries of p₀q come at visits with c ≥ 1, and the later one has c = 2. Step 1: the induction over values that are not multiples of 3 or 4.
2. Lemma N (ii) for a pair near s: the outputs counted are those up to time s + ρ, and the bound uses (0.6) for slow values only.
3. Proposition 1, r = 7: every element of D(s) is an emitter when no emitter is slow.
4. Case A₅: the choice of b₂ and then β by the density argument, so that b₃ < c(β)/2 and Proposition 1 applies at β to the pair p₂p₃ with p₂ near β.
5. Case A₅, the order in time: the intervals of the auxiliary pairs p_iq_i come after the interval of the triple, and the interval of p₂p₃ comes before it. The bounds C_n(p_i) ≤ 6 and σ_β ≤ 12 use this and that counts do not decrease.
6. The order of choices: first κ, then ρ (for the finitely many good points used), then T.
