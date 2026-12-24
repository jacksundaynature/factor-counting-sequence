# The value 11 occurs infinitely often in A124056

**Theorem 7.** 11 occurs infinitely often in A124056.

**Status (2026-12-24).** Hand proof, 1 AI referee in two rounds. The first report (`reviews/ANS-591-a124056-eleven.md`) found a gap in the set-up of the first version and gave a repair; the second (`reviews/ANS-598-a124056-eleven-confirm.md`) checked the repaired text and found Theorem 7 proved. There is no Lean proof of Theorem 7, and no human has checked it. The proof uses Theorem 1 (7 is infinite), Lemma 1, Lemma 2′ and Lemma 3 of `notes/09_seven_eight.md`, the limit functions and Lemma 7 of `notes/11_nine.md`, and Lemma Z and the appendix (Lemmas P, N, K and the choice of sizes) of `notes/12_ten.md`. These have the status given there (Theorem 1 also has a Lean proof; the others are hand proofs with 1 AI referee). It does not use that 8, 9 or 10 is infinite.

**What the referee saw.** OpenAI Codex read the first version of this note (`reviews/ANS-591`). It found one gap. The first version used the values 3 ≤ v ≤ 300 as the family for which fast and slow are defined, but it also counted every emitter outside D(s) as slow. An emitter larger than 300 would have been neither fast nor slow. The referee's repair, made in §2, takes the family 3 ≤ v ≤ L, where L is the maximum of 300 and the finitely many emitters; the bounds on outputs stay at 300. The referee also pointed out that the words "and no output is 10" in Step 2 of Lemma Z in note 12 must be left out here (§1). It found the remaining steps correct and checked the finite lists with a separate program. Codex then read the revised text (`reviews/ANS-598`) and found these changes correct and the theorem proved; this second report is a check of the changes, not a new review of the parts that had not changed. After it only the status texts and references were changed. The same referee gave the repair and checked it. The pull request named below gives the same family of models for its own proof, so the referee may not be independent of the source of the method.

**Used later.** `notes/14_twelve.md` proves that 12 occurs infinitely often. It uses Theorem 7 and the set-up of §§2 and 4.2. Nothing here depends on it.

**Notation.** a(1) = 1 and a(t+1) = #{s ≤ t : a(s) | a(t)}. The notation is that of `notes/09_seven_eight.md`, `notes/11_nine.md` and `notes/12_ten.md`: visits, outputs, C_N, U, V, Z, P_N(x), Lemma 1, Lemma 2′, the facts (0.x), emitters, time x, φ_v, fast and slow values, D(t), r(t), good points, (1), random products, Lemma 7, near and small, k(s). The letters p, q denote primes. A number is *covered* by a set E if it is a multiple of an element of E.

**Whose argument this is.** The comparison of time intervals and sizes of primes, and the forced consecutive outputs of a product of primes, come from the argument of **@Valdemar1703** that 7 occurs infinitely often in A384336 (pull request [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431)). Claude (an AI system made by Anthropic) added the limit functions, fast values and random products in `notes/11_nine.md`, and Lemma Z, Lemmas N, P, K and the order in time of auxiliary pairs in `notes/12_ten.md` (now in its appendix, except Lemma Z; the last from the referee's report on note 12). Here Claude added the case analysis of §3, Lemma B, the use of Lemma 7 at the size of the pairs inside a product of three primes, and the case B₁ with auxiliary pairs placed before the triple. Any error is ours.

**From here on we assume that 11 is finite.** The j-th visit of a prime outputs j + 2, so the ninth visit outputs 11. Hence large primes have at most **8** visits. Every emitter outputs every large integer exactly once, so there are at most 8 emitters. Four of them are 3, 4, 5, 7 (Theorem 1 of note 09 for 7). We use these facts about emitters.

- (E1) An emitter e is not a multiple of another infinite value ≥ 3 (by definition). So e is not a multiple of 3, 4, 5 or 7 unless e ∈ {3, 4, 5, 7}, and e ≠ 11. The only integer in [6, 12] that is not a multiple of 3, 4, 5 or 7 is 11; so every emitter other than 3, 4, 5, 7 is at least 13. For such an e, the numbers ke with 3 ≤ k ≤ 10 are multiples of 3, 4, 5 or 7, and 11e ≥ 143. So **among the integers up to 142, the only multiples of e that are not multiples of 3, 4, 5 or 7 are e and 2e.**
- (E2) A fast prime is infinite, hence an emitter. If 22 is infinite, it is an emitter, because its only proper divisor ≥ 3 is 11.
- (E3) (Fast, slow and D(s) refer to the family of values fixed in §2, which contains all emitters.) A fast emitter e lies in D(s), since its proper divisors ≥ 3 are finite, hence slow. So every emitter that is not in D(s) is slow at s.
- (E4) If no emitter is slow at s, every element of D(s) is an emitter. *Proof.* Let d ∈ D(s) be infinite but not an emitter. Its least infinite divisor e ≥ 3 is an emitter and a proper divisor of d. By the definition of D(s), e is not fast. So e is a slow emitter.

## 1. Lemma Z

Lemma Z of note 12 is stated for a large prime with exactly s visits, 4 ≤ s ≤ 8. Its proof does not need that 10 is finite. The words "and no output is 10" at the end of Step 2 there use it, and we leave them out; nothing depends on them. Step 3 is a statement about sequences only: every admissible sequence has an output in 𝒱 (the integers in [5, 30] that are not multiples of 3 or 4), and 10 is one of the values in 𝒱. (Remark there: "It does cover the case that 11 is finite.") If 11 is finite, every large prime has between 4 and 8 visits, because 3, 4, 5, 7 deliver it. So Z_N ≥ U_N^{1−o(1)}, and by Lemma 3 of note 09, φ_3(x) = φ_4(x) = φ_5(x) = x. Hence **3, 4, 5 ∈ D(t) at every good t**, and the other elements of D(t) are not multiples of 3, 4 or 5. (Part (a) of the program repeats Step 3 for s = 4, …, 8.)

## 2. Limit functions, and three facts at a good point

We use §§2–3 of `notes/11_nine.md` with these changes: the family of values is 3 ≤ v ≤ L, with L defined next; "not 9" becomes "not 11"; k ≤ 3 primes in a random product.

*The family.* There are at most 8 emitters. Let L be the maximum of 300 and all emitters. The limit functions φ_v, fast and slow, D(t), the good points, the constant c in (1) and the function c(t) of note 12, appendix A.2, are all defined with the family 3 ≤ v ≤ L. This is a finite family that does not depend on T, so Helly's theorem, Lemma 2′ and the proofs of (1) and Lemma 7 apply as before. Now every emitter is either fast or slow at s, as (E3) and Lemma K need. Statements about outputs are only needed for outputs ≤ 300.

*Bound.* The integers in [3, 89] that are not multiples of 3, 4, 5 or 7 are the thirty numbers 11, 13, 17, 19, 22, 23, 26, 29, 31, 34, 37, 38, 41, 43, 46, 47, 53, 58, 59, 61, 62, 67, 71, 73, 74, 79, 82, 83, 86, 89. An infinite value ≥ 3 is a multiple of an emitter. An infinite one of these thirty numbers is therefore a multiple of an emitter other than 3, 4, 5, 7. There are at most four such emitters, and by (E1) each divides at most two of the thirty numbers. So at most eight of the thirty are infinite, and at least 22 values in [3, 89] are finite. Let p < q be large primes. The j-th visit of pq outputs y_j = 2 + j + σ_j with σ_j = C(p) + C(q) ≤ 16, and the outputs increase. So exactly σ_j of the integers in [3, y_j] are not among the first j outputs. By (0.4), large values do not output a finite value in [3, 300]. If y_j ≥ 89, the 22 finite values would all be missing, but σ_j ≤ 16. So every output of pq is at most 88, and pq has at most 86 visits. The first output of a product of three large primes is then at most 3 + 3·8 + 3·86 = 285, and with r ≤ 8 the forced run ends at most at 292 < 300. With this, Lemma 7 holds with the same proof (part (c) uses only that pairs have fewer than 100 visits). Its consequence (2) reads: if (a)–(d) hold, the first r(t) visits of P in J have the consecutive outputs y, …, y + r(t) − 1, with y = 3 + Σ C_n(Q) over the proper divisors Q > 1 of P. These numbers are covered by D(t), and none is 11. We call such a sequence *admissible for D(t)*.

Lemmas P, N and K of note 12 (appendix A.1) hold with the same proofs, with 7 replaced by 8, the family v ≤ 200 by v ≤ L, and the bound 200 for outputs by 300:

- **Lemma P.** Every prime or pair of size exponent less than s − 3ρ has at least k(s) visits before J.
- **Lemma N.** For a random prime or pair Q near s, except for an event of probability o(1): (i) C(Q) ≥ r(s) at the start of J; (ii) every output ≤ 300 of a visit of Q at a position up to time s + ρ is fast at s, hence covered by D(s) and not 11. In particular, **if 7 is slow at s, a prime near s has at most 4 visits up to time s + ρ**, because its fifth visit outputs 7.
- **Lemma K.** r(s) + #(emitters that are slow at s) ≤ 8, and a prime near s has at most 8 − #(slow emitters) visits up to time s + ρ.

The visits of a product of two large primes output infinite values (by (0.4)), so their outputs are covered by the set of emitters, and none is 11.

## 3. Pairs: D(s) at every good point

Let

- B₁ = {3, 4, 5, 17},  A₅ = {3, 4, 5, 7, 17},  A₆ = {3, 4, 5, 7, 17, 19},
- G₇ = {3, 4, 5, 7, 19, 22, 23},  G₈ = {3, 4, 5, 7, 13, 19, 22, 23},  G₈′ = {3, 4, 5, 7, 19, 22, 23, 26}.

**Proposition 1′.** At every good s, D(s) is one of these six sets. For a random pair pq with p small and q near s, except for an event of probability O(κ) + o(1), σ = C(p) + C(q) at the start of J is

| D(s) | B₁ | A₅ | A₆ | G₇ | G₈, G₈′ |
|---|---|---|---|---|---|
| σ | 12 | 11 | 12 or 13 | 15 or 16 | 16 |

and in the case B₁, C(q) = 4 and C(p) = 8.

*Proof.* Apply Lemma 7 at s with k = 2, b₁ < c/2 and b₂ = s − b₁, together with Lemma N for q and Lemma P for p. With positive probability we get a pair with r consecutive outputs y, …, y + r − 1 admissible for D(s), where y = 3 + σ, C(p) ∈ [k, 8] and C(q) ∈ [r, h]. Here h = 4 if 7 ∉ D(s) (then 7 is slow, as it is infinite), and h = 8 − #(slow emitters) otherwise (Lemma K). So k + r ≤ σ ≤ 16 and y + r − 1 ≤ 26. Here k ≥ 3, and k counts 3, 4, 5, the prime elements of D(s) and 22 if it is in D(s) (E2), and all elements if no emitter is slow (E4). An element of D(s) larger than 26 covers no number ≤ 26; it only increases r. The elements ≤ 26 other than 3, 4, 5 are among 7, 13, 14, 17, 19, 22, 23, 26 (not 11, which is finite). An element g covers 13, 17, 19 or 23 only if g is that prime, and covers 22 only if g = 22.

- *r = 3, D(s) = {3, 4, 5}.* 7 is slow, so C(q) ≤ 4 and 9 ≤ y ≤ 15. Not covered by {3, 4, 5}: 11, 13, 14, 17. Every run of three starting in [9, 15] contains one of them.
- *r = 4, 7 ∉ D(s), D(s) = {3, 4, 5, g}.* C(q) = 4, so 10 ≤ y ≤ 15. Not covered by {3, 4, 5}: 11, 13, 14, 17, 19. Runs starting at 10, 11 contain 11; the runs starting at 12, 13, 14 contain two of 13, 14, 17, and no g covers two of them. The run 15, …, 18 needs g = 17. Then y = 15, **D(s) = B₁, σ = 12**, and since C(q) = 4, C(p) = 8.
- *r = 4, D(s) = {3, 4, 5, 7}.* 11 ≤ y ≤ 19. Not covered: 11, 13, 17, 19, 22. Every run of four starting in [11, 19] contains one of them.
- *r ≥ 5.* Then h ≥ C(q) ≥ 5, so 7 ∈ D(s), k ≥ 4 and y ≥ 3 + 4 + r. Not covered by {3, 4, 5, 7} in [12, 26]: 13, 17, 19, 22, 23, 26.
  - *r = 5, D(s) = {3, 4, 5, 7, g}.* 12 ≤ y ≤ 19. The run starting at 12 needs g = 13; the run starting at 14 needs g = 17; the runs starting at 13, 15, …, 19 contain two of the numbers above. With g prime, k = 5 and y ≥ 13. So **D(s) = A₅ and σ = 11**.
  - *r = 6, D(s) = {3, 4, 5, 7, g, g′}.* 13 ≤ y ≤ 19. The run starting at 13 needs {g, g′} = {13, 17}; the runs starting at 14, 15, 16 need {17, 19}; the runs starting at 17, 18, 19 contain three of the numbers above. With two prime elements, k = 6 and y ≥ 15. So **D(s) = A₆ and σ ∈ {12, 13}**.
  - *r = 7.* 14 ≤ y ≤ 19. The runs starting at 14, 15 need 17, 19 ∈ D(s), so k ≥ 6 and y ≥ 16: impossible. The run starting at 16 needs 17, 19, 22 ∈ D(s), so k ≥ 7 and y ≥ 17: impossible. The run starting at 17 needs 17, 19, 22, 23: eight elements. The runs starting at 18 and 19 need 19, 22, 23, so D(s) = G₇, k = 7, y ≥ 17. So **D(s) = G₇ and σ ∈ {15, 16}**.
  - *r = 8.* By Lemma K no emitter is slow, so by (E4) k = 8, σ = 16 and y = 19. The run 19, …, 26 needs elements covering 19, 22, 23 and 26, that is 19, 22, 23 and one of 13, 26. So **D(s) ∈ {G₈, G₈′} and σ = 16**.
- *r ≥ 9* is impossible by Lemma K.

Part (b) of the program repeats this list. ∎

## 4. Three primes

### 4.1 The cases A₆, G₇, G₈, G₈′

**Lemma B.** Let D(s) be one of A₆, G₇, G₈, G₈′, and let F be the set of emitters not in D(s). Let pq be a product of two large primes such that σ ≥ 6 at each of its visits, and such that its outputs are covered by D(s) ∪ F and are not 11. Then pq has at most 50 visits.

*Proof.* All elements of these four sets are emitters (E2, E4), so |F| ≤ 8 − |D(s)|, that is |F| ≤ 2, 1, 0, 0. Each contains 7, so by (E1) an element f ∈ F covers at most two integers up to 142 that are not covered by D(s), namely f and 2f. Suppose that pq has 51 visits, and let t = σ₁ ∈ [6, 16]. The outputs are y_j = 2 + j + σ_j, and exactly σ₅₁ − t ≤ 16 − t integers in [3 + t, y₅₁] are not outputs. The interval I_t = [3 + t, 53 + t] lies in [3 + t, y₅₁] and in [9, 69]. Every integer in I_t that is not covered by D(s) ∪ F is not an output. So the number of integers in I_t that are not covered by D(s) is at most 16 − t + 2|F|. The integers in [9, 60] not covered by D(s) are:

| D(s) | not covered, in [9, 60] | 16 − t + 2\|F\| |
|---|---|---|
| A₆ | 11, 13, 22, 23, 26, 29, 31, 37, 41, 43, 46, 47, 53, 58, 59 | 20 − t |
| G₇ | 11, 13, 17, 26, 29, 31, 34, 37, 41, 43, 47, 53, 58, 59 | 18 − t |
| G₈ | 11, 17, 29, 31, 34, 37, 41, 43, 47, 53, 58, 59 | 16 − t |
| G₈′ | 11, 13, 17, 29, 31, 34, 37, 41, 43, 47, 53, 58, 59 | 16 − t |

For every t ∈ [6, 16], I_t contains [19, 59]. The numbers of the list in [19, 59] are 13, 11, 10, 10 (rows A₆, G₇, G₈, G₈′). They exceed the last column for t ≥ 8 (A₆, G₇) and for t ≥ 7 (G₈, G₈′). In the remaining cases t ∈ {6, 7}, so I_t starts at 9 or 10 and contains the whole list, of 15, 14, 12, 13 numbers. The last column is at most 14, 12, 10, 10 there. So the count is too large in every case. ∎

(Part (c) of the program repeats this bound and finds by search that the longest histories have 40, 39, 39, 34 visits.)

**Case D(s) ∈ {A₆, G₇, G₈, G₈′}.** Apply Lemma 7 at s with k = 3 and three different sizes b₁, b₂, b₃ with sum s, such that all b_i and b_i + b_j are good, and Lemma 7 (a) at the three points b_i + b_j to the pairs. By Lemma P each prime and each pair has at least k(s) ≥ 6 visits at the start n of J. The first visit of a pair p_ip_j comes after time (b_i + b_j) − ρ by Lemma 7 (a). By then 3, 4, 5, which are fast everywhere, have delivered both primes, so σ ≥ 6 at every visit of the pair. By §2 the outputs of the pairs are covered by the emitters and are not 11. By Lemma B each pair has at most 50 visits by n, and each prime has at most 8. So

    y = 3 + Σ C_n(p_i) + Σ C_n(p_ip_j) ∈ [3 + 18 + 18, 3 + 24 + 150] = [39, 177],

and y, …, y + r(s) − 1, with r(s) ≥ 6, are covered by D(s). Let U consist of the primes in [37, 181], the numbers 2p for the primes 29 ≤ p ≤ 89, and 121:

    U = 37, 41, 43, 47, 53, 58, 59, 61, 62, 67, 71, 73, 74, 79, 82, 83, 86, 89, 94, 97, 101, 103, 106, 107, 109, 113, 118, 121, 122, 127, 131, 134, 137, 139, 142, 146, 149, 151, 157, 158, 163, 166, 167, 173, 178, 179, 181.

The elements of the four sets are 3, 4, 5, 7, 13, 17, 19, 22, 23 and 26. None of them divides an element of U: a prime ≥ 37 has no such divisor; 2p with p ≥ 29 is not a multiple of 4, of an odd prime below 29, or of 22 or 26; and 121 = 11² is odd and not a multiple of 3, 5, 7, 13, 17, 19, 23. Consecutive elements of U differ by at most 6. So every interval [y, y + 5] with 39 ≤ y ≤ 177 contains an element of U, which is not covered by D(s). This is a contradiction. (The next admissible runs start at 182 for A₆ and at 242 for G₇, G₈, G₈′; part (f) of the program.)

### 4.2 Case A₅

*Choice of the sizes and order in time.* As in note 12, appendix A.2 and A.3: c = c(s) is the constant of (1) at s; b₂ < c/4 and β = b₂ + b₃ are chosen by the density argument, with b₃ < min(b₂, c(β)/2); b₁ = s − β. So p₁ is near s, p₂ and p₃ are small, the pairs p₁p₂ and p₁p₃ are near s, and the pair p₂p₃ has size β, with p₂ near β and p₃ small with respect to β. The auxiliary pairs p_iq_i are chosen as there, so that every J(p_iq_i) begins after J(P) ends. J(p₂p₃), at β, ends before J(P) begins. The near pairs have the sizes s − b₃ and s − b₂, which we also choose good; as b₂, b₃ are fixed before ρ, their intervals end before J(P) begins. We apply, besides the lemmas used in note 12, appendix A.3, Lemma 7 with k = 2 at s − b₃ and at s − b₂ to the pairs p₁p₂ and p₁p₃. Let n be the start of J(P); all counts are at n unless said otherwise. By Proposition 1′, r(s) = 5. All elements of A₅ are emitters, so k(s) = 5. Let F be the set of the other emitters. They are slow at s (E3), so |F| ≤ 3 by Lemma K, and the elements of F are at least 13 and not multiples of 17 (E1).

- *(a) Primes.* C_n(p_i) ∈ {5, 6}, by the argument of note 12, appendix A.3: Lemma P gives at least 5. At the start of J(p_iq_i), which is later than n, Proposition 1′ gives C(p_i) + C(q_i) = 11 with C(q_i) ≥ 5 (Lemma P; J(p_iq_i) begins after time s − 3ρ/4), so C(p_i) ≤ 6 there, and counts do not decrease.
- *(b) The near pairs p₁p_i (i = 2, 3).* By Lemma 7 at s′ = s − b₃ (or s − b₂), the pair has no visit before J(p₁p_i), and its first r(s′) ≥ 3 visits in J(p₁p_i) output 3 + σ′, 4 + σ′, 5 + σ′, where σ′ = C(p₁) + C(p_i) at the start of J(p₁p_i). These visits come before time s + ρ, so by Lemma N (ii) their outputs are covered by A₅ and are not 11. Here 6 ≤ σ′ ≤ 12. Not covered by A₅ in [9, 23]: 11, 13, 19, 22, 23. The only runs of three covered by A₅ that start in [9, 15] start at 14 and 15. So σ′ ∈ {11, 12}. Up to n, σ ≤ C_n(p₁) + C_n(p_i) ≤ 12. If σ′ = 12, the outputs are 15, 16, 17, 18 and the next would be 19; so the pair has at most 4 visits by n, against Lemma P. So σ′ = 11, the outputs start 14, …, 18, and then at most one integer is skipped; 19 and 22 are not covered, so the longest possible sequence is 14, 15, 16, 17, 18, 20, 21. So the number n_i of visits by n satisfies 5 ≤ n_i ≤ 7.
- *(c) The small pair p₂p₃.* It has at least 5 visits (Lemma P). Since J(p₂p₃) ends before n, σ_β ≤ C_n(p₂) + C_n(p₃) ≤ 12 at its start. By Proposition 1′ at β, (σ_β, r(β)) is (12, 4), (11, 5) or (12, 6), and σ ≤ 12 at its visits up to n. So its outputs are consecutive from 14 with at most one integer skipped, or consecutive from 15 with none skipped. They are covered by A₅ ∪ F (§2). The numbers 19, 22, 23, 26, 29 are not covered by A₅, and by (E1) an element of F covers at most one of them (two of them would be e and 2e, but 13 is not among them). If |F| ≤ 2 and the pair had 13 visits by n, its outputs would contain at least three of 19, 22, 23, 26. If |F| = 3 and it had 15 visits, its outputs would contain at least four of 19, 22, 23, 26, 29. So c = C_n(p₂p₃) ≤ 12 if |F| ≤ 2, and c ≤ 14 if |F| = 3.
- *(d) |F| ≤ 2.* y = 3 + Σ C_n(p_i) + n₂ + n₃ + c ∈ [3 + 15 + 5 + 5 + 5, 3 + 18 + 7 + 7 + 12] = [33, 47].
- *(e) |F| = 3.* There are three slow emitters, so by Lemma K, C_n(p₁) ≤ 5, hence C_n(p₁) = 5. In (b), σ′ ≤ 5 + 6 = 11, so σ′ = 11. This gives C(p_i) = 6 at the start of J(p₁p_i), so C_n(p_i) = 6 (i = 2, 3). σ stays 11, so the outputs are 14, …, 18 and the next would be 19: n_i = 5. So y = 3 + 5 + 6 + 6 + 5 + 5 + c = 30 + c ∈ [35, 44].

In both cases 33 ≤ y ≤ 47, and y, …, y + 4 must be covered by A₅. Not covered by A₅: 37, 38, 41, 43, 46, 47. Every run of five starting in [33, 47] contains one of them. (The runs of five covered by A₅ that start in [14, 120] start at 14, 32 and 48; part (d) of the program.) This is a contradiction. So **D(s) ≠ A₅ at every good s.**

### 4.3 Case B₁

*Choice of the sizes.* The sizes b₁, b₂, b₃ and β are chosen as in §4.2. The auxiliary pairs are now placed *before* the triple: let q₂, q₃ be further independent random primes of the sizes s − b₂ and s − b₃ (near s), and write δ_i = log p_i / log T − b_i and ε_i = log q_i / log T − (s − b_i). We ask that ρ/12 < δ_i < ρ/8 (i = 1, 2, 3) and −ρ/8 < ε_i < −ρ/12 (i = 2, 3). These are the conditions of note 12, appendix A.3, with the signs reversed. They lie in the windows of width ρ/3, and have probability at least a constant θ > 0 that does not depend on ρ. Then P has size exponent at least s + ρ/4, and each p_iq_i has size exponent at most s + ρ/24. So for small κ every J(p_iq_i) ends before J(P) begins. p₁ and the near pairs still have size exponent below s, as β and b₃ are fixed before ρ. We apply Lemma 7 at s with k = 3 to P, Lemma 7 at β, at s − b₃ and at s − b₂ with k = 2 to p₂p₃, p₁p₂ and p₁p₃, and Proposition 1′ at s to (p₂, q₂), (p₃, q₃) and at β to (p₃, p₂). We choose κ, then ρ, then T as in note 12, appendix A.3. Let n be the start of J(P).

Here r(s) = 4 and k(s) = 4. 7 is slow at s; it is an emitter. Let F be the set of the emitters other than 3, 4, 5, 7, 17. They are slow at s (E3), so 4 + 1 + |F| ≤ 8 by Lemma K, that is |F| ≤ 3.

- *Primes.* C_n(p₁) = 4: at least r(s) = 4 by Lemma N (i), at most 4 by Lemma N (ii), since the fifth visit would output 7. C_n(p₂) = C_n(p₃) = 8: at the start of J(p_iq_i), which is before n, Proposition 1′ gives C(p_i) = 8 (case B₁), and counts do not decrease.
- *The near pairs p₁p_i.* As in §4.2 (b), the first three visits output 3 + σ′, 4 + σ′, 5 + σ′, all covered by B₁ and not 11, where 6 ≤ σ′ ≤ 4 + 8 = 12. Not covered by B₁ in [9, 19]: 11, 13, 14, 19. The only run of three covered by B₁ starting in [9, 15] starts at 15. So σ′ = 12, and σ stays 12 up to n. The outputs are 15, 16, 17, 18, and the next would be 19, which is not covered. With Lemma P, each near pair has exactly 4 visits by n.
- *The small pair p₂p₃.* By §4.2, D(β) ≠ A₅. So by Proposition 1′ at β its first sum is σ₁ := σ_β ∈ {12, 13, 15, 16}. Its sums do not decrease and are at most 16, and its outputs are covered by E = {3, 4, 5, 7, 17} ∪ F and are not 11. It has at most 22 visits. *Proof.* Suppose it has 23. Then exactly S = σ₂₃ − σ₁ ≤ 4 integers in [3 + σ₁, 25 + σ₁ + S] are not outputs. The interval [19, 37] lies in it. Not covered by {3, 4, 5, 7, 17} in [19, 37]: 19, 22, 23, 26, 29, 31, 37. By (E1), each f ∈ F covers at most one of these: f and 2f both in [19, 37] is impossible. So at least four of them are not outputs, which forces σ₁ = 12 and S = 4, and the outputs together with the four skipped integers fill [15, 41]. Not covered by {3, 4, 5, 7, 17} in [15, 41]: 19, 22, 23, 26, 29, 31, 37, 38, 41. Only f = 19 covers two of them (19 and 38), so F covers at most four, and at least five are skipped. This is a contradiction. ∎ (Part (e) of the program finds the bound 22 by search. From the start (11, 5), which is excluded, it would be 24.)
- At least 4 visits of p₂p₃ come from Lemma P. So, with c = C_n(p₂p₃) ∈ [4, 22],

    y = 3 + 4 + 8 + 8 + 4 + 4 + c = 31 + c ∈ [35, 53].

Not covered by B₁ in [35, 56]: 37, 38, 41, 43, 46, 47, 49, 53. Consecutive ones differ by at most 4, so no run of four starting in [35, 53] is covered by B₁. (The runs of four covered by B₁ that start in [20, 120] start at 32, 33, 54, 63, 114; part (e) of the program.) This is a contradiction.

By Proposition 1′ and §§4.1–4.3, no good point exists. But almost every point is good. So 11 is infinite. ∎

## 5. Computation (not used in the proof)

`python3 compute/check_a124056_eleven.py` (about one second) prints: (a) for s = 4, …, 8, the number of sequences of Step 3 of Lemma Z without an output in 𝒱 (zero); (b) the sets D(s) and sums σ that pass the conditions of Proposition 1′, with further elements up to 26 and any number of larger ones (the six sets of §3); (c) the bound of Lemma B (50, 49, 49, 44) and the longest pair histories found by search (40, 39, 39, 34, with F up to 300); (d) the lists for case A₅ (near pairs at most 7 visits; the small pair at most 11 for |F| ≤ 2 and at most 14 for |F| = 3); (e) the lists for case B₁ (the small pair at most 22); (f) the set U and the admissible runs in the ranges used (none); (g) the first 2·10⁵ terms, where 11 occurs 644 times, and a check of the formula 2 + C(p) + C(q) + C(pq), with the counts including the current term, at 1372 visits of products of two primes ≥ 37 (no mismatch). The proof does not need these lists: each is checked by hand in §§1, 3 and 4.

The proof gives no rate. In the first 10⁶ terms 11 occurs 2030 times (`notes/09_seven_eight.md`, §7).

## 6. Where an error would matter most

1. §1: Lemma Z of note 12 does not need that 10 is finite. §2: the family of values contains all emitters, so that every emitter outside D(s) is slow at s.
2. Proposition 1′, r = 8: every element of D(s) is an emitter when no emitter is slow (E4), so σ = 16.
3. Lemma B: the bound σ ≥ 6 at every visit of a pair (Lemma 7 (a) at b_i + b_j, and 3, 4, 5 fast everywhere), and (E1), which needs 7 ∈ D(s).
4. Case A₅: Lemma 7 at the size s′ of a near pair, so that its first three outputs are consecutive from 3 + σ′; and the case |F| = 3 with Lemma K.
5. Case B₁: the auxiliary pairs placed before the triple (C_n(p₂) = C_n(p₃) = 8), and D(β) ≠ A₅, which uses §4.2 at the good point β.
6. The order of choices: first κ, then ρ (for the finitely many good points used), then T.
