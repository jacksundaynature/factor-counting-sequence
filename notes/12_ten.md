# The value 10 occurs infinitely often in A124056

**Theorem 6.** 10 occurs infinitely often in A124056.

**Status (2026-12-25).** Hand proof (second version) and Lean proof. **Lean:** `Parent.ten_infinite`, in [a384336-lagged-divisor-counting](https://github.com/jacksundaynature/a384336-lagged-divisor-counting), `lean/Landing/P10Final.lean` (with `P10Fast` to `P10Triple5`). This version of the note follows the steps of the Lean proof. The two differ in the foundations: Lean takes limits along an ultrafilter, uses differentiability instead of density points for the good points, and chooses the primes by levels (the techniques of the Lean proof for 9, named in the status of `notes/11_nine.md`); it takes all primes of a construction in one random product. **AI referee** (OpenAI Codex): the first version was found proved after a repair (`reviews/ANS-585-a124056-ten.md`, `reviews/ANS-589-a124056-ten-confirm.md`); the present case A₅ (§4.3) was found proved as a separate text (`reviews/ANS-638-a124056-ten-A5.md`); and the changes in this version (Lemma R in §2, the case r = 7 of Proposition 1, §4) were found proved and the appendix identical to the first version, with the conclusion that this version proves Theorem 6 (`reviews/ANS-654-a124056-ten-v2-confirm.md`). This last report is a check of the changes, not a new review of the unchanged parts; after it only the status texts were changed. The same referee gave the repair of the first version and checked it. The pull request named below gives the same family of models for its own proof, so the referee may not be independent of the source of the method. No human has checked the note. The proof uses Theorem 1 (7 is infinite), Lemma 1, Lemma 2′ and Lemma 3 of `notes/09_seven_eight.md`, and the limit functions and Lemma 7 of `notes/11_nine.md`, which have the status given there. It does not use that 8 or 9 is infinite.

**What changed from the first version.** §1 and the beginning of §2 are unchanged. The first version is the one that the Lean proof formalized with changes; those changes are now part of the text.
- Lemma R (deliveries before the interval) takes the place of Lemma P and of part (i) of Lemma N. Lemma S is part (ii) of Lemma N.
- The case r = 7 of Proposition 1 counts all visits of a prime and does not compare times; Lemma K is not used.
- The first version showed that 7 and 17 are fast at every point. This is not used now: the bound σ ≥ 10 for pairs comes from Proposition 1 at the sizes of the two primes.
- In case A₆ the bound 20 for pairs is a count of finite values, without cases.
- In case A₅ the auxiliary pairs have a size slightly larger than s, and there is no density argument.

The parts of the first version that `notes/13_eleven.md` and `notes/14_twelve.md` use (Lemmas P, N and K, the choice of the sizes, and the order in time) are kept in the appendix with their wording unchanged. The proof of Theorem 6 does not use the appendix. Nothing here depends on notes 13 and 14.

**Notation.** a(1) = 1 and a(t+1) = #{s ≤ t : a(s) | a(t)}. The notation is that of `notes/09_seven_eight.md` and `notes/11_nine.md`: visits, outputs, C_N, U, V, Z, P_N(x) (the sum of C_N(d) over the proper divisors d of x), Lemma 1 (inversion), Lemma 2′, the facts (0.x), emitters, time x, φ_v, fast and slow values, D(t), good points, (1), random products and Lemma 7. The letters p, q denote primes.

**Whose argument this is.** The comparison of time intervals and sizes of primes, and the forced consecutive outputs of a product of primes, come from the argument of **@Valdemar1703** that 7 occurs infinitely often in A384336 (pull request [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431)). Claude (an AI system made by Anthropic) added the limit functions, fast values and random products in `notes/11_nine.md`. Here Claude added Lemma Z, Lemmas R and S (§2) and the case analysis of §§3–4. The idea of bounding the counts of the three primes in case A₅ by auxiliary pairs whose intervals come later is the referee's (`reviews/ANS-585`). Any error is ours.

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

*Remark.* For s = 9 the check fails: c = (0, 2, 2) gives the outputs 12, 15, 16. So Lemma Z is stated for s ≤ 8 only. This covers the case that 11 is finite (s ≤ 8); it is not used here, but in `notes/13_eleven.md`. (Corrected: an earlier version said that the case that 12 is finite is not covered. In that case large values do not output 12, so the history above does not occur: for s = 9 the first output 12 + c₁ is 13 or 14, which is in 𝒱. So the same proof should work for s = 9 if 12 is finite. `notes/14_twelve.md`, §1, gives this proof and uses it; the referee of that note found it correct.)

## 2. Limit functions, and two facts at a good point

We use §§2–3 of `notes/11_nine.md` with these changes: the family of values is 3 ≤ v ≤ 200; "not 9" becomes "not 10"; k ≤ 3 primes in a random product. By Lemmas 3 and Z, φ_3(x) = φ_4(x) = φ_5(x) = x. So 3, 4, 5 ∈ D(t) at every good t, and the other elements of D(t) are not multiples of 3, 4 or 5. Lemma 7 needs a bound, independent of T, for the number of visits of a product of two large primes, and the family v ≤ 200 must contain the first outputs of products of three large primes. *Bound.* The integers in [3, 61] that are not multiples of 3, 4, 5 or 7 are the twenty numbers 11, 13, 17, 19, 22, 23, 26, 29, 31, 34, 37, 38, 41, 43, 46, 47, 53, 58, 59, 61. Besides 3, 4, 5, 7 there are at most three emitters, and an infinite one of these twenty numbers is a multiple of one of them. Such an emitter e is at least 11, and among the twenty numbers it divides at most e and 2e (3e, 4e, 5e are excluded, and 6e > 61). So at most six of the twenty are infinite, and with 10 there are at least fifteen finite values in [3, 61]. Let p < q be large primes. The j-th visit of pq outputs y_j = 2 + j + σ_j with σ_j = C(p) + C(q) ≤ 14 (j = 1, 2, …), and the outputs increase, so exactly σ_j of the integers in [3, y_j] are not among the first j outputs. By (0.4) large values do not output a finite value in [3, 61]. If y_j ≥ 61, these fifteen values would all be missing, but σ_j ≤ 14. So every output of pq is at most 60, and pq has at most 58 visits. The first output of a product of three large primes is then at most 3 + 3·7 + 3·58 = 198 < 200. With this, Lemma 7 holds with the same proof. Its consequence (2) there reads: if (a)–(d) hold, the first r(t) visits of P in J have the consecutive outputs y, …, y + r(t) − 1, with y = 3 + Σ C_n(Q) over the proper divisors Q > 1 of P. If y + r(t) − 1 ≤ 200, they are multiples of elements of D(t), and none is 10. We call such a sequence *admissible for D(t)*.

Let s be a good point and c the constant of (1) at s. For a random prime or pair Q as in §3 of note 11 we say that Q is *near* s if its size exponent is in (s − c/2, s), and *small* if it is less than c/2. Let k(s) be the number of emitters in D(s), and let r = r(s).

**Lemma R (deliveries before the interval).** Let P be a random product at s as in §3 of note 11, let Q be a proper divisor > 1 of P, and let b < s be the sum of the sizes of the primes in Q. Let v ∈ D(s), and suppose that φ_d(s) < b for every proper divisor d ≥ 3 of v. Then, except for an event of probability o(1), v has output Q before J(P). In particular:
- (i) every emitter in D(s) has output Q before J(P), so C(Q) ≥ k(s) at the start of J(P);
- (ii) if b > s − c, every element of D(s) has output Q before J(P), so C(Q) ≥ r(s) at the start of J(P).

*Proof.* Let m be the maximum of the numbers φ_d(s) for the proper divisors d ≥ 3 of v (m = 0 if there are none). Take ρ so small that b < s − 4ρ and m < b − 2ρ. Let z be a grid point in [s − ρ, s − 3ρ/4]; for small κ it lies before J(P). By (1), φ_v(z) ≥ z − κρ, so at time z, C(v) ≥ T^{s−2ρ} for large T, and this exceeds Q ≤ T^{b+ρ/2} by a power of T. As in the proof of Lemma 7 (b), all integers up to C(v) − 1, except at most Σ C(d) + O(1), are outputs of v by time z, where d runs over the proper divisors d ≥ 3 of v. As φ_d is nondecreasing, φ_d(z) ≤ φ_d(s) ≤ m, so there are at most T^{m+ρ} exceptions for large T. A given Q has probability at most K/Q ≤ K·T^{−(b−ρ/2)}. So Q is an exception with probability at most K·T^{m−b+3ρ/2} → 0.

(i) The proper divisors d ≥ 3 of an emitter are finite, so φ_d(s) = 0. (ii) The proper divisors d ≥ 3 of an element of D(s) are slow at s, so φ_d(s) ≤ s − c by (1). In both cases different values output Q at different positions. ∎

**Lemma S (outputs of near objects).** Let Q be a random prime or pair near s. Except for an event of probability o(1), every output ≤ 200 of a visit of Q at a position up to time s + ρ is fast at s, hence admissible for D(s).

*Proof.* If v ≤ 200 is slow at s, then by (0.6) at most C(v) + 1 ≤ T^{s−c+o(1)} different values have a visit up to time s + ρ with output v, while a given Q has probability at most K/Q ≤ K·T^{−(s−c/2−ρ)}. For ρ < c/4 the sum tends to 0. ∎

In particular, **if 7 is slow at s, a prime near s has at most 4 visits before J,** because its fifth visit outputs 7.

## 3. Pairs: D(s) at every good point

**Proposition 1.** At every good s, either D(s) = A₅ := {3, 4, 5, 7, 17}, or D(s) = A₆ := {3, 4, 5, 7, 17, 19}. For a random pair pq with p small and q near s, except for an event of probability O(κ) + o(1), σ = C(p) + C(q) at the start of J is 11 in the first case and 12 or 13 in the second.

*Proof.* Apply Lemma 7 at s with k = 2, b₁ < c/2 and b₂ = s − b₁, together with Lemma R for p and q and Lemma S for q. With positive probability we get a pair with r consecutive admissible outputs starting at y = 3 + σ, where C(p) ∈ [k, 7], C(q) ∈ [r, min(7, h)], and h = 4 if 7 ∉ D(s), h = 7 otherwise. So k + r ≤ σ ≤ 7 + min(7, h). Here k ≥ 3, and k counts 3, 4, 5 and every prime element of D(s). Elements of D(s) larger than 23 divide none of the numbers below; they only increase r.

- *7 ∉ D(s).* Then r ≤ C(q) ≤ 4.
  - r = 3, D(s) = {3, 4, 5}: 9 ≤ y ≤ 14. The numbers 10, 11, 13, 14 are not admissible, and every three consecutive numbers starting in [9, 14] contain one of them.
  - r = 4, D(s) = {3, 4, 5, g}: C(q) = 4, so 10 ≤ y ≤ 14. A run starting at 10 contains 10. Every run of four starting in [11, 14] contains two of 11, 13, 14, 17, which are not multiples of 3, 4 or 5 and are pairwise coprime; g cannot divide both.
- *7 ∈ D(s).* Then k ≥ 4 and 3 + k + r ≤ y ≤ 17.
  - r = 4, D(s) = {3, 4, 5, 7}: 11 ≤ y ≤ 17. Not admissible: 10, 11, 13, 17, 19. Every run of four starting in [11, 17] contains one of them.
  - r = 5, D(s) = {3, 4, 5, 7, g}: 12 ≤ y ≤ 17. Not admissible for {3, 4, 5, 7}: 13, 17, 19. The runs of five starting at 13, 15, 16, 17 contain two of them. The run starting at 12 needs g = 13; the run starting at 14 needs g = 17. In both cases g is a fast prime, so k = 5, σ ≥ 10 and y ≥ 13. So **g = 17 and σ = 11**.
  - r = 6, D(s) = {3, 4, 5, 7, g, h}: 13 ≤ y ≤ 17. Not admissible for {3, 4, 5, 7}: 13, 17, 19, 22. The run starting at 13 needs {g, h} = {13, 17}, and the runs starting at 14, 15, 16 need {g, h} = {17, 19}; the run starting at 17 contains 17, 19, 22. With two fast primes, k = 6 and σ ≥ 12, so y ≥ 15. So **D(s) = A₆ and σ ∈ {12, 13}**.
  - r = 7: then all elements of D(s) are emitters. Suppose that v ∈ D(s) is not. Then v has an infinite proper divisor ≥ 3, and this is a multiple of an emitter e. So e is a proper divisor ≥ 3 of v; hence e is not fast, and e ∉ D(s). The seven elements of D(s) output q by Lemma R (ii), and e outputs q because an emitter outputs every large integer. These eight outputs are at different positions, so q has at least 8 visits. This is a contradiction. So k = 7 and σ ≥ 14, y = 17. The run 17, …, 23 contains 17, 19, 22, 23, which need four different elements besides 3, 4, 5, 7. This is a contradiction.

The program `compute/check_a124056_ten.py`, part (b), repeats this list. ∎

So |D(t)| ≥ 5 at every good t, and 3, 4, 5, 7, 17 ∈ D(t).

## 4. Three primes

### 4.1 The order of the intervals

Let s be good. In each case below we choose finitely many positive sizes, all different, and independent random primes of these sizes, as in §3 of note 11: the exponent log p / log T of a prime of size b lies in (b − ρ/6, b + ρ/6), and p has probability proportional to 1/p. Three of them are p₁, p₂, p₃, of sizes b₁, b₂, b₃ with b₁ + b₂ + b₃ = s, and P = p₁p₂p₃. We consider a finite list of products of one, two or three of these primes; with a product, its divisors > 1 are also in the list. The *point* of a product is the sum of the sizes of its primes. All points of the list are good.

We apply Lemma 7 to each product Q of the list at its own point, and Lemma S at s to the pairs for which this is said below. Each application fails with probability O(κ) + o(1), where O(κ) does not depend on ρ. So we first choose κ small, then ρ small (for the finitely many points of the list), then T large, and all of them hold together with positive probability. Fix such primes.

Let Q be a product of the list, t its point, and J(Q) its interval. The exponent of Q differs from t by less than ρ/2, and η = 4κρ. For κ ≤ 1/32 it follows that J(Q) lies after time t − ρ and not after time t + ρ. We take ρ so small that 2ρ ≤ |t − t′| for any two different points t, t′ of the list. Then **if t < t′ are the points of Q and Q′, J(Q) ends before J(Q′) begins.** In particular, the interval of a proper divisor of Q ends before J(Q) begins.

By Lemma 7 (a), Q has no visit before J(Q), and by Lemma 7 (b) and Proposition 1 it has at least |D(t)| ≥ 5 visits in J(Q). So:

- (A) every product of the list has at least 5 visits from the end of its interval on;
- (B) at every visit of a pair of the list, both of its primes have at least 5 visits.

Let n be the start of J(P). By (A), C_n(p_i) ≥ 5 and C_n(p_ip_j) ≥ 5. For a pair pq write σ_j for C(p) + C(q) at its j-th visit. The j-th output is y_j = 2 + j + σ_j; σ_j is nondecreasing and y_j is increasing. By (B) and the bound 7 for primes, 10 ≤ σ_j ≤ 14.

By consequence (2) of Lemma 7 at s, P has r(s) consecutive outputs y, …, y + r(s) − 1, where

    y = 3 + Σ C_n(p_i) + Σ C_n(p_ip_j),                                                                      (3)

and if they are at most 200, they are multiples of elements of D(s).

### 4.2 Case D(s) = A₆

Choose three different sizes b₁, b₂, b₃ with sum s such that all b_i and b_i + b_j are good. The list consists of the p_i, the p_ip_j and P.

*Every pair p_ip_j has at most 20 visits up to n.* Suppose that it has 21. The first 21 outputs are different and lie in [2 + 1 + 10, 2 + 21 + 14] = [13, 37], which has 25 elements. Consider 22, 23, 26, 29, 31, 37. None of them is a multiple of an element of A₆, and no integer ≥ 3 divides two of them. An infinite value ≥ 3 is a multiple of an emitter. The six elements of A₆ are emitters (17 and 19 are primes that are fast at s, so they are infinite), and there are at most 7 emitters. So at most one of the six numbers is infinite. The other five or more are finite, and by (0.4) large values do not output them. So at most 20 elements of [13, 37] are outputs. This is a contradiction.

So by (3), with the bound 7 for primes,

    33 = 3 + 15 + 15 ≤ y ≤ 3 + 21 + 60 = 84.

There is no run of six consecutive numbers starting in [33, 84] that are all multiples of elements of A₆: the primes 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89 are not, and consecutive ones differ by at most 6, so each interval [y, y + 5] with 33 ≤ y ≤ 84 contains one of them. As r(s) = 6, this is a contradiction.

### 4.3 Case D(s) = A₅

*The point s + γ.* 19 is slow at s, since a fast prime is in D(s). As φ₁₉ is continuous at s, there is δ > 0 such that s + δ < 4 and 19 is slow at every u ∈ (s, s + δ). If such a u is good, then 19 ∉ D(u), so D(u) = A₅ by Proposition 1.

*The sizes.* Let c be the constant of (1) at s. Choose b₂ ≠ b₃ in (0, min(c, s)/4) and put b₁ = s − b₂ − b₃. Then choose γ ∈ (0, δ). Besides p₁, p₂, p₃ we take primes q₁, q₂, q₃, where q_i has size s + γ − b_i. The list consists of the thirteen products

    p_i,   q_i,   p₁p₂, p₁p₃, p₂p₃,   P = p₁p₂p₃,   p_iq_i.

We ask that the points b_i, s − b_i, s + γ and s + γ − b_i (i = 1, 2, 3) are good and that the six sizes are different. This is possible: choose b₂, then b₃, then γ; at each step only a null set is excluded. All these points lie in (0, 4). Here b₁ > s/2 > b₂, b₃, and s − b₃, s − b₂, s − b₁ are the points of p₁p₂, p₁p₃, p₂p₃. The number γ is fixed before κ, ρ and T. The pairs p₁p₂ and p₁p₃ are near s, because their points are greater than s − c/4; we apply Lemma S at s to them. The point of P is s and that of p_iq_i is s + γ, so **J(P) ends before each J(p_iq_i) begins.**

*Step 1: C_n(p_i) ∈ {5, 6}.* Consider p_iq_i at the point s + γ, where D = A₅. By consequence (2) of Lemma 7, its first five visits in J(p_iq_i) have consecutive outputs, starting at 3 + σ, where σ = C(p_i) + C(q_i) at the start of J(p_iq_i). These outputs are multiples of elements of A₅. As 10 ≤ σ ≤ 14, the first output is in [13, 17]. It is not 13, because 13 is not a multiple of an element of A₅. If it is 15, 16 or 17, then 19 is one of the five outputs, and 19 is not a multiple of an element of A₅. So the first output is 14 and σ = 11. As C(q_i) ≥ 5 by (B), we get C(p_i) ≤ 6 at the start of J(p_iq_i). This is later than n, and counts do not decrease. So C_n(p_i) ≤ 6, and C_n(p_i) ≥ 5 by (A).

Hence **10 ≤ σ_j ≤ 12 at every visit of p₁p₂, p₁p₃ and p₂p₃ up to n**.

*Step 2: p₁p₂ and p₁p₃ have at most 7 visits up to n.* Let Q be one of them. By Lemma S, every output ≤ 200 of a visit of Q up to time s + ρ, so in particular up to n, is fast at s, hence a multiple of an element of A₅. Suppose that Q has 8 visits up to n. The first eight outputs are different and lie in [2 + 1 + 10, 2 + 8 + 12] = [13, 22]. In this interval 13, 19 and 22 are not multiples of elements of A₅, so only 7 values remain. This is a contradiction.

*Step 3: p₂p₃ has at most 12 visits up to n.* Let β = b₂ + b₃ = s − b₁. By Lemma 7 (d) at β, the first output of p₂p₃ is a multiple of an element of D(β) ⊆ A₆. So it is not 13, and σ₁ ≥ 11. Suppose that p₂p₃ has 13 visits up to n. The first thirteen outputs are different and lie in [2 + 1 + 11, 2 + 13 + 12] = [14, 27], which has 14 elements. We show that at least two elements of this interval are not outputs of p₂p₃; this is a contradiction.

Consider 19, 22, 23, 26. None of them is a multiple of 3, 4, 5, 7 or 17, and no integer ≥ 3 divides two of them. As in §4.2, 3, 4, 5, 7, 17 are emitters and there are at most two others. So at most two of the four numbers are infinite, since different ones would need different further emitters. The other two or more are finite, and by (0.4) large values do not output them.

*Step 4: the run of P.* By (3), (A) and Steps 1–3, 3 + 15 + 15 ≤ y ≤ 3 + 18 + 7 + 7 + 12, that is, 33 ≤ y ≤ 47, and y, …, y + 4 are multiples of elements of A₅. Every interval [y, y + 4] with 33 ≤ y ≤ 47 contains one of 37, 41, 43, 47:

- 33 ≤ y ≤ 37 gives 37;
- 38 ≤ y ≤ 41 gives 41;
- y = 42, 43 gives 43;
- 44 ≤ y ≤ 47 gives 47.

These four primes are not multiples of elements of A₅. (The runs 32, …, 36 and 48, …, 52, which start just outside this range, consist of such multiples.) This is a contradiction.

By Proposition 1 one of the two cases holds at every good s. So 10 is infinite. ∎

## 5. Computation (not used in the proof)

`python3 compute/check_a124056_ten.py` (well under a second) prints: (a) for s = 4, …, 8, the number of histories of Lemma Z without an output in 𝒱 (zero); (b) the sets D(s) and sums σ that pass the conditions of Proposition 1, with further elements up to 23 and any number of larger ones (only A₅ with σ = 11 and A₆ with σ ∈ {12, 13}); (c) the finite checks of §4: the count for pairs and the runs in case A₆, and Steps 1–4 of case A₅ (an enumeration gives at most 11 visits for p₂p₃ instead of 12; the proof does not need this). The proof does not need these lists: each is also checked by hand in §§1, 3 and 4.

The proof gives no rate. In the first 10⁶ terms 10 occurs 2117 times (`notes/09_seven_eight.md`, §7).

## 6. Where an error would matter most

1. Lemma Z, Step 2: both deliveries of p₀q come at visits with c ≥ 1, and the later one has c = 2. Step 1: the induction over values that are not multiples of 3 or 4.
2. Lemma R: the exceptions are counted at a grid point z before s, where φ_d(z) ≤ φ_d(s), and b, m are fixed before ρ. Lemma S for a pair near s: the outputs counted are those up to time s + ρ, and the bound uses (0.6) for slow values only.
3. Proposition 1, r = 7: an emitter e outside D(s) gives q an eighth visit at some time, which need not be before J.
4. §4.1: the order of the choices (sizes, then κ, then ρ, then T), and that J(Q) ends before J(Q′) begins when the point of Q is smaller.
5. Case A₅, Step 1: the bound C(p_i) ≤ 6 is carried back from the start of J(p_iq_i) to n; it uses D(s + γ) = A₅.
6. Case A₅, Steps 2 and 3: Lemma S is applied at s, not at the point of the pair, and to all visits up to n. The first output of p₂p₃ is fast at β, while its later outputs are only known to be infinite.

## Appendix. Parts of the first version used in notes 13 and 14

The proof of Theorem 6 above does not use this appendix. The text of A.1–A.3 is that of the first version of this note, with the wording unchanged; `notes/13_eleven.md` and `notes/14_twelve.md` refer to it. "Proposition 1" is Proposition 1 of §3. In A.2 and A.3, s is a good point with D(s) = A₅.

### A.1 Near and small objects, and Lemmas P, N and K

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

### A.2 The choice of the sizes

*Choice of the sizes.* For a good point t let c(t) be the minimum of t/4 and of one quarter of the numbers t − φ_v(t), for the v ≤ 200 that are slow at t (c(t) = t/4 if there are none). By continuity at t, c(t) can serve as the constant of (1) at t, and c is measurable and positive on the good points. The sets H_j = {t good : c(t) > 1/j} cover the good points, so almost every good point is a density point of some H_j that contains it. We use c = c(s) as the constant of (1) at s. Choose b₂ < c/4 with this property for some j, such that b₂ and s − b₂ are good. Points β of H_j come arbitrarily close to b₂ from the right, in a set of positive measure. Choose such a β with 0 < b₃ := β − b₂ < min(b₂, 1/(2j)), such that also b₃, s − β and s − b₃ are good (this removes only null sets). Then b₃ < c(β)/2. Put b₁ = s − β. So p₁ is near s, p₂ and p₃ are small, the pairs p₁p₂ and p₁p₃ are near s, and the pair p₂p₃ has size β, with p₂ near β and p₃ small with respect to β.

### A.3 The order in time, and the counts of the primes

*The order in time.* Let q₁, q₂, q₃ be further independent random primes of the sizes s − b₁ = β (small), s − b₂ and s − b₃ (near s), chosen in the same way. Write δ_i = log p_i / log T − b_i and ε_i = log q_i / log T − (s − b_i). We ask in addition that −ρ/8 < δ_i < −ρ/12 and ρ/12 < ε_i < ρ/8 for i = 1, 2, 3. By Mertens' theorem and independence this has probability at least a constant θ > 0, for large T, and θ does not depend on ρ. Then P = p₁p₂p₃ has size exponent at most s − ρ/4, and each auxiliary pair p_iq_i has size exponent at least s − ρ/24. The interval J of a product of size exponent S lies between time S − 2η and time S + 2η, with η = 4κρ. So for small κ every interval J(p_iq_i) begins after J(P) ends, and J(p₂p₃), at β, ends before J(P) begins.

We apply Lemma 7 at s with k = 3 to P, Lemma 7 at β with k = 2 to p₂p₃, Lemma 7 (a) at the good points s − b₃ and s − b₂ to the pairs p₁p₂ and p₁p₃, Proposition 1 at s to the pairs (p₂, q₂), (p₃, q₃) and (q₁, p₁), and Proposition 1 at β to the pair (p₃, p₂). Each of these fails with probability O(κ) + o(1). We choose κ so small that the sum of these failure probabilities is less than θ, then ρ small, then T large. Then all of them hold together with the conditions on δ_i and ε_i, with positive probability. Let n be the start of J(P); all counts are at n unless said otherwise.

- *Primes.* Each p_i has at least 5 visits (Lemma P). At the start of J(p_iq_i), which is later than n, Proposition 1 gives C(p_i) + C(q_i) = 11 (for i = 1 the pair is (q₁, p₁)), and there C(q_i) ≥ 5 by Lemma P, as J(p_iq_i) begins after time s − 3ρ/4. So C(p_i) ≤ 6 there, and since counts do not decrease, C_n(p_i) ≤ 6. Hence C_n(p₁), C_n(p₂), C_n(p₃) ∈ {5, 6}.
