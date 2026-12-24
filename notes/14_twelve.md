# The value 12 occurs infinitely often in A124056

**Theorem 8.** 12 occurs infinitely often in A124056.

**Status (2026-12-24).** Hand proof, 1 AI referee in two rounds. The first report (`reviews/ANS-605-a124056-twelve.md`) found the theorem proved after one local repair, which the referee gave and which is made in §4.2 below; the second (`reviews/ANS-610-a124056-twelve-confirm.md`) checked the repaired text and found it correct. There is no Lean proof of Theorem 8, and no human has checked it. The proof uses Theorem 1 (7 is infinite), Lemma 1, Lemma 2′ and Lemma 3 of `notes/09_seven_eight.md`, the limit functions and Lemma 7 of `notes/11_nine.md`, Lemma Z and the appendix (Lemmas P, N, K and the choice of sizes) of `notes/12_ten.md`, and Theorem 7 (11 is infinite) of `notes/13_eleven.md`, with the changes made there (the family of values 3 ≤ v ≤ L). These have the status given there (Theorem 1 also has a Lean proof; the others are hand proofs with 1 AI referee). It does not use that 8, 9 or 10 is infinite.

**What the referee saw.** OpenAI Codex read the first version of this note (`reviews/ANS-605`). It found one gap: in case A₅ (§4.2, case m ≥ 1) the first version said that by continuity at s, C(e) ≥ T^{φ_e(s)−o(1)} at time n; with ρ fixed before T → ∞, continuity gives only an exponent close to φ_e(s) when ρ is small. The referee gave the repair now in §4.2 (a fixed margin ε and a point z before J(P)). It found all other parts correct, including the order of the arguments in the last case of §4.4, checked the finite lists with separate programs, and corrected the count of the records of Proposition 1″ that the request had given (§5). Codex then read the revised text (`reviews/ANS-610`) and found the repair correct and the theorem proved; this second report is a check of the changes, not a new review of the parts that had not changed. After it only the status texts were changed. The same referee gave the repair and checked it. The pull request named below gives the same family of models for its own proof, so the referee may not be independent of the source of the method.

**Notation.** a(1) = 1 and a(t+1) = #{s ≤ t : a(s) | a(t)}. The notation is that of `notes/09_seven_eight.md`, `notes/11_nine.md`, `notes/12_ten.md` and `notes/13_eleven.md`: visits, outputs, C_N, U, V, Z, P_N(x), Lemma 1, Lemma 2′, the facts (0.x), emitters, time x, φ_v, fast and slow values, D(t), r(t), good points, (1), random products, Lemma 7, near and small, k(s), J. The letters p, q denote primes. A number is *covered* by a set E if it is a multiple of an element of E. Counts include the current term: the j-th visit of a value v outputs Σ_{d | v} C(d), where C(1) = 2 and C(2) = 1. So the j-th visit of a large prime outputs j + 2, the j-th visit of pq outputs 2 + j + C(p) + C(q), and the j-th visit of 2q outputs 3 + j + C(q).

**Whose argument this is.** The comparison of time intervals and sizes of primes, and the forced consecutive outputs of a product of primes, come from the argument of **@Valdemar1703** that 7 occurs infinitely often in A384336 (pull request [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431)). Claude (an AI system made by Anthropic) added the limit functions, fast values and random products in `notes/11_nine.md`, Lemma Z, Lemmas N, P, K and the order in time of auxiliary pairs in `notes/12_ten.md` (now in its appendix, except Lemma Z), and the case analysis and Lemma B of `notes/13_eleven.md`. Here Claude added the visits of 2q in case B₁, the case distinction by φ_e(s) of the slow emitters in case A₅, and the treatment of an element larger than 31 in §4.4. Any error is ours.

**From here on we assume that 12 is finite.** The j-th visit of a prime outputs j + 2, so the tenth visit outputs 12. Hence large primes have at most **9** visits. Every emitter outputs every large integer exactly once, so there are at most 9 emitters. Five of them are 3, 4, 5, 7, 11 (Theorem 1 of note 09 for 7, Theorem 7 of note 13 for 11). We use these facts about emitters.

- (E1) An emitter e is not a multiple of another infinite value ≥ 3 (by definition). So e is not a multiple of 3, 4, 5, 7 or 11 unless e ∈ {3, 4, 5, 7, 11}. Every integer in [6, 12] is a multiple of 3, 4, 5 or 7 or equal to 11, so every emitter other than 3, 4, 5, 7, 11 is at least 13. For such an e, the numbers ke with 3 ≤ k ≤ 12 are multiples of 3, 4, 5, 7 or 11, and 13e ≥ 169. So **among the integers up to 168, the only multiples of e that are not multiples of 3, 4, 5, 7 or 11 are e and 2e.**
- (E2) A fast prime is infinite, hence an emitter. 22 is not an emitter, since 11 is infinite.
- (E3) (Fast, slow and D(s) refer to the family of values fixed in §2, which contains all emitters.) A fast emitter e lies in D(s), since its proper divisors ≥ 3 are finite, hence slow. So every emitter that is not in D(s) is slow at s.
- (E4) If no emitter is slow at s, every element of D(s) is an emitter (proof as in note 13).

## 1. Lemma Z

Lemma Z of note 12 is stated for a large prime with exactly s visits, 4 ≤ s ≤ 8. We use it for 5 ≤ s ≤ 9: if 12 is finite, every large prime has between 5 and 9 visits, because 3, 4, 5, 7, 11 deliver it. Steps 1 and 2 of the proof do not depend on s, except that the words "and no output is 10" at the end of Step 2 are left out, as in note 13, and replaced by "and no output is 12" (large values do not output the finite value 12, by (0.4)). Step 3 becomes: *for 4 ≤ s ≤ 9, every sequence of Step 2 with no output 12 has an output in 𝒱* (the integers in [5, 30] that are not multiples of 3 or 4). For s ≤ 8, the proof of Step 3 in note 12 shows that every sequence without an output in 𝒱 has an output 12 (s = 5: c = (0, 0, 2); s = 6: c = (0, 2); s = 7, 8: the first entry forces the output 12, once the outputs 10 and 11, which are in 𝒱, are excluded); so with no output 12 there is none. For s = 9 the first output is 12 + c₁; it is not 12, so it is 13 or 14, and both are in 𝒱. (Part (a) of the program repeats Step 3 for s = 4, …, 9.) So Z_N ≥ U_N^{1−o(1)}, and by Lemma 3 of note 09, φ_3(x) = φ_4(x) = φ_5(x) = x. Hence **3, 4, 5 ∈ D(t) at every good t**, and the other elements of D(t) are not multiples of 3, 4 or 5.

## 2. Limit functions, and three facts at a good point

We use §2 of `notes/13_eleven.md` with these changes: "not 11" becomes "not 12", 8 becomes 9, and the list of non-covered numbers is changed as follows.

*The family.* There are at most 9 emitters. Let L be the maximum of 300 and all emitters. The limit functions φ_v, fast and slow, D(t), the good points, the constant c in (1) and the function c(t) of note 12, appendix A.2, are all defined with the family 3 ≤ v ≤ L. Every emitter is fast or slow at s.

*Bound.* The integers in [3, 83] that are not multiples of 3, 4, 5, 7 or 11 are the 26 numbers 13, 17, 19, 23, 26, 29, 31, 34, 37, 38, 41, 43, 46, 47, 53, 58, 59, 61, 62, 67, 71, 73, 74, 79, 82, 83. An infinite one of them is a multiple of an emitter other than 3, 4, 5, 7, 11; there are at most four such emitters, and by (E1) each divides at most two of the 26 numbers. So at least 18 of them are finite, and with 12 at least 19 values in [3, 83] are finite. Let p < q be large primes. The j-th visit of pq outputs y_j = 2 + j + σ_j with σ_j = C(p) + C(q) ≤ 18, and exactly σ_j of the integers in [3, y_j] are not among the first j outputs. By (0.4), large values do not output a finite value in [3, 300]. So y_j ≤ 82, and pq has at most 80 visits. The first output of a product of three large primes is at most 3 + 3·9 + 3·80 = 270, and with r ≤ 9 the forced run ends at most at 278 < 300. Lemma 7 holds with the same proof (part (c) uses only that pairs have fewer than 100 visits). Its consequence (2) reads: if (a)–(d) hold, the first r(t) visits of P in J have the consecutive outputs y, …, y + r(t) − 1, with y = 3 + Σ C_n(Q) over the proper divisors Q > 1 of P. These numbers are covered by D(t), and none is 12. We call such a sequence *admissible for D(t)*.

Lemmas P, N and K of note 12 (appendix A.1) hold with the same proofs, with 7 replaced by 9, the family v ≤ 200 by v ≤ L, and the bound 200 for outputs by 300:

- **Lemma P.** Every prime or pair of size exponent less than s − 3ρ has at least k(s) visits before J.
- **Lemma N.** For a random prime or pair Q near s, except for an event of probability o(1): (i) every element of D(s) has output Q before J, so C(Q) ≥ r(s) at the start of J; (ii) every output ≤ 300 of a visit of Q at a position up to time s + ρ is fast at s, hence covered by D(s) and not 12. The proof uses only that Q is near s and that each value of Q has probability at most K/Q; so it holds also for Q = 2q with q a random prime near s. In particular, **if 7 is slow at s, a prime near s has at most 4 visits up to time s + ρ**, because its fifth visit outputs 7.
- **Lemma K.** r(s) + #(emitters that are slow at s) ≤ 9, and a prime near s has at most 9 − #(slow emitters) visits up to time s + ρ.

The visits of a product of two large primes output infinite values (by (0.4)), so their outputs are covered by the set of emitters, and none is 12.

## 3. Pairs: D(s) at every good point

**Proposition 1″.** At every good s, D(s) is one of the following, with r = r(s) = |D(s)|, and for a random pair pq with p small and q near s, except for an event of probability O(κ) + o(1), σ = C(p) + C(q) at the start of J is as stated. Here w ∈ {11, 22}, z ∈ {13, 26}, and x denotes one further element, about which nothing is claimed.

| r | D(s) | σ |
|---|---|---|
| 4 | B₁ = {3, 4, 5, 17} (and then C(q) = 4, C(p) = 8) | 12 |
| 5 | A₅ = {3, 4, 5, 7, 17} | 11 |
| 6 | A₆ = {3, 4, 5, 7, 17, 19} | 12 or 13 |
| 6 | {3, 4, 5, 7, w, 23} | 17 |
| 7 | {3, 4, 5, 7, 17, 19, 22} | 13 |
| 7 | {3, 4, 5, 7, 19, w, 23} | 15 or 16 |
| 7 | {3, 4, 5, 7, w, 23, z} | 17, or 18 if w = 11 |
| 8 | {3, 4, 5, 7, 19, w, 23, x} | 15 |
| 8 | {3, 4, 5, 7, 19, w, 23, z} | 16 |
| 8 | {3, 4, 5, 7, w, 23, z, x} | 17, or 18 if w = 11 |
| 9 | {3, 4, 5, 7, 11, 23, 29, z, x} | 18 |

*Proof.* Apply Lemma 7 at s with k = 2, b₁ < c/2 and b₂ = s − b₁, together with Lemma N for q and Lemma P for p. With positive probability we get a pair with r consecutive outputs y, …, y + r − 1 admissible for D(s), where y = 3 + σ, C(p) ∈ [k, 9] and C(q) ∈ [r, h]. The visits of q up to time s + ρ output 3, 4, …, C(q) + 2, which are fast. So C(q) ≤ 4 if 7 ∉ D(s); C(q) ≤ 8 if 11 ∉ D(s), since 11 is not fast then; and C(q) ≤ 9 − #(slow emitters) by Lemma K. Every emitter not in D(s) is slow (E3); 7 and 11 are emitters. So k + r ≤ σ ≤ 18, y + r − 1 ≤ 29, and r ≤ 9. Here k ≥ 3 counts 3, 4, 5 and the prime elements of D(s) (E2), and all elements if no emitter is slow (E4). An element of D(s) larger than 29 covers no number ≤ 29; it only increases r. The elements ≤ 29 other than 3, 4, 5 are among 7, 11, 13, 14, 17, 19, 22, 23, 26, 29. In a run of at most 9 consecutive numbers, an element g ≥ 11 covers at most one number. The number 12 is never admissible.

- *7 ∉ D(s).* Then C(q) ≤ 4, so r ≤ 4 and y ≤ 3 + 9 + 4 = 16. Not covered by {3, 4, 5} in [9, 19]: 11, 13, 14, 17, 19. *r = 3, D(s) = {3, 4, 5}:* 9 ≤ y ≤ 16, and every run of three starting in [9, 16] contains 12 or one of these. *r = 4, D(s) = {3, 4, 5, g}:* C(q) = 4, so 10 ≤ y ≤ 16. Runs starting at 10, 11, 12 contain 12; those starting at 13, 14, 16 contain two of 13, 14, 17, 19, and g covers at most one. The run 15, …, 18 needs g = 17: **D(s) = B₁, σ = 12, C(q) = 4, C(p) = 8**.
- *7 ∈ D(s).* Then k ≥ 4 and y ≥ 3 + k + r. Not covered by {3, 4, 5, 7} in [11, 29]: 11, 13, 17, 19, 22, 23, 26, 29; 11 covers 11 and 22 (not both in one run), 13 covers 13 and 26, and each other element covers at most one of them.
  - *r = 4, D(s) = {3, 4, 5, 7}:* 11 is slow, so y ≤ 3 + 9 + 8 = 20. Every run of four starting in [11, 20] contains 12 or one of 11, 13, 17, 19, 22.
  - *r = 5:* 12 ≤ y ≤ 21. A run of five starting in [12, 21] must contain at most one non-covered number and not 12: only the run 14, …, 18 (non-covered: 17). So **D(s) = A₅, σ = 11**.
  - *r = 6:* 13 ≤ y ≤ 21, at most two non-covered numbers. Runs starting at 13 and 14 need {13, 17} and {17, 19}, two prime elements, so k ≥ 6 and y ≥ 15: impossible. Starting at 15, 16: {17, 19}, **A₆, σ ∈ {12, 13}**. Starting at 17, 18, 19, 21: three non-covered numbers. Starting at 20: 22, 23, so **D(s) = {3, 4, 5, 7, w, 23}, σ = 17**.
  - *r = 7:* 14 ≤ y ≤ 21, at most three non-covered numbers. Starting at 14, 15: 17, 19 and one more element; k ≥ 6, y ≥ 16: impossible. Starting at 16: 17, 19, 22; with w = 11, k = 7 and y ≥ 17: impossible; so **{3, 4, 5, 7, 17, 19, 22}, σ = 13**. Starting at 17: four. Starting at 18, 19: 19, 22, 23, so **{3, 4, 5, 7, 19, w, 23}, σ ∈ {15, 16}**. Starting at 20, 21: 22, 23, 26, so **{3, 4, 5, 7, w, 23, z}**, σ ∈ {17, 18}; σ = 18 means C(q) = 9, so 11 ∈ D(s).
  - *r = 8:* 15 ≤ y ≤ 21, at most four non-covered numbers. Starting at 15: 17, 19, 22, so k ≥ 6 and y ≥ 17: impossible. Starting at 16, 17: 17, 19, 22, 23, so k ≥ 7 and y ≥ 18: impossible. Starting at 18: 19, 22, 23 and a further element x: **σ = 15**. Starting at 19: 19, 22, 23, 26: **σ = 16**. Starting at 20 and 21: 22, 23, 26 and x: **σ ∈ {17, 18}**, and σ = 18 needs 11 ∈ D(s) as before.
  - *r = 9:* by Lemma K no emitter is slow, so 11 ∈ D(s), k = 9 by (E4), σ = 18 and y = 21. The run 21, …, 29 needs 11 (for 22), 23, z (for 26), 29 and one further element.
- *r ≥ 10* is impossible by Lemma K.

Part (b) of the program lists the same sets, with the possible further elements up to 29 written out. ∎

The pairs (σ, r) that occur for D(s) ∉ {B₁, A₅} are (12, 6), (13, 6), (13, 7), (15, 7), (15, 8), (16, 7), (16, 8), (17, 6), (17, 7), (17, 8), (18, 7), (18, 8), (18, 9).

## 4. Three primes

### 4.1 Case B₁

Let s be good with D(s) = B₁ = {3, 4, 5, 17}. Then 7 is slow at s. Let q be a random prime near s. By Lemma N for q and for 2q, except for an event of probability o(1): (i) each of 3, 4, 5, 17 outputs q and 2q before J; (ii) the outputs of the visits of 2q up to time s + ρ are covered by B₁ and are not 12, and q has at most 4 visits up to time s + ρ.

The outputs of a value increase, so each of 3, 4, 5, 17 outputs q before 2q. The j-th visit of 2q outputs y_j = 3 + c_j + j, where c_j is C(q) at that visit; c_j is nondecreasing and at most 4. Consider the visit of 2q, say the j₀-th, at which the last of 3, 4, 5, 17 delivers it. All four have delivered q before, so c_{j₀} = 4 and j₀ ≥ 4, and y_{j₀} ≥ 11. The numbers in [11, 14] are 11, 13, 14 (not covered by B₁) and 12, so y_{j₀} ≥ 15. Let j* be the first visit with y_{j*} ≥ 15. Since y₁ = 4 + c₁ ≤ 8, j* ≥ 2, and y_{j*−1} ≤ 10. As y_{j*} − y_{j*−1} = 1 + c_{j*} − c_{j*−1} ≤ 5, y_{j*−1} = 10, c_{j*−1} = 0 and c_{j*} = 4. Then 10 = 3 + 0 + (j* − 1) gives j* = 8, and c₁ = … = c₇ = 0, so y₁, …, y₇ = 4, 5, …, 10. But 7 is not covered by B₁. This is a contradiction. (Part (c) of the program finds no such history.) So **D(s) ≠ B₁ at every good s.**

(The same argument does not work if 11 is finite, as then 12 may be an output; for example 4, 5, 6, 8, 9, 10, 12, 15.)

**Consequence.** Every set in Proposition 1″ other than B₁ contains 7. So 7 ∈ D(x) at every good x, and φ_7(x) = x for almost every x, hence for every x. So **3, 4, 5, 7 are fast everywhere.** When a pair p_ip_j inside a product of three primes is visited for the first time, which is after time (b_i + b_j) − ρ by Lemma 7 (a) at the good point b_i + b_j, these four values have delivered both primes, so **σ ≥ 8 at every visit of such a pair.** Also, for every good t, D(t) has at least 6 elements once case A₅ is excluded (§4.2).

### 4.2 Case A₅

*Choice of the sizes and order in time.* As in §4.2 of note 13: c = c(s), b₂ and β = b₂ + b₃ are chosen by the density argument of note 12, appendix A.2, with b₃ < min(b₂, c(β)/2), and b₁ = s − β. The argument there allows any b₂ outside a null set in (0, c/4); we ask in addition that **b₂ < ½ min{φ_e(s) : e a slow emitter with φ_e(s) > 0}** (no condition if there is no such e). The auxiliary pairs p_iq_i are chosen as there, with q₁ of size β and q₂, q₃ near s, so that every J(p_iq_i) begins after J(P) ends; J(p₂p₃) ends before J(P) begins; the near pairs p₁p₂, p₁p₃ have the good sizes s − b₃, s − b₂ and their intervals end before J(P) begins. Let n be the start of J(P); counts are at n unless said otherwise. By Proposition 1″, r(s) = 5 and k(s) = 5. The emitters other than 3, 4, 5, 7, 17 are 11 and the elements of a set F; they are slow at s (E3), so 5 + 1 + |F| ≤ 9 by Lemma K, |F| ≤ 3, and the elements of F are at least 13 and not multiples of 17.

- *(a) Primes.* C_n(p_i) ∈ {5, 6}, as in note 13: Lemma P gives at least 5; at the start of J(p_iq_i), C(p_i) + C(q_i) = 11 with C(q_i) ≥ 5.
- *(b) Near pairs.* As in note 13, §4.2 (b): 11 is not fast, so it is not covered by A₅, and the only runs of three covered by A₅ (and not containing 12) that start in [9, 15] start at 14 and 15. So σ′ = 11, and the number n_i of visits by n satisfies 5 ≤ n_i ≤ 7; if σ stays 11 up to n, the outputs are 14, …, 18 and the next would be 19, so n_i = 5.
- *(c) The small pair p₂p₃.* σ_β ≤ C_n(p₂) + C_n(p₃) ≤ 12, so by Proposition 1″ at β, (σ_β, r(β)) is (11, 5) or (12, 6) ((12, 4) would mean D(β) = B₁, excluded by §4.1). Its outputs are consecutive from 14 with at most one integer skipped, or from 15 with none skipped, and they are covered by A₅ ∪ {11} ∪ F. Not covered by A₅ ∪ {11}: 19, 23, 26, 29, 31 (22 is covered by 11), and each f ∈ F covers at most one of them (E1; 13 is not among them). Twelve visits would give outputs containing at least two of 19, 23, 26; fifteen visits at least three of 19, 23, 26, 29; seventeen visits at least four of 19, 23, 26, 29, 31. So c = C_n(p₂p₃) ≤ 11 if |F| ≤ 1, c ≤ 14 if |F| = 2, c ≤ 16 if |F| = 3.
- *(d)* y = 3 + Σ C_n(p_i) + n₂ + n₃ + c ≥ 3 + 15 + 5 + 5 + 5 = 33. The runs of five covered by A₅ (and not containing 12) that start in [14, 120] start at 14, 32 and 48 (part (d) of the program). So it suffices to show y ≤ 47.

*|F| = 3.* There are four slow emitters, so C_n(p₁) ≤ 5 by Lemma K, hence C_n(p₁) = 5. Then σ′ ≤ 5 + 6 = 11, so σ′ = 11, C(p_i) = 6 at the start of J(p₁p_i), C_n(p_i) = 6, σ stays 11 and n_i = 5. So y = 3 + 17 + 10 + c ≤ 46.

*|F| ≤ 1.* y ≤ 3 + 18 + 7 + 7 + 11 = 46.

*|F| = 2.* Let m be the number of slow emitters e (11 and the elements of F) with φ_e(s) > 0.

- *m ≥ 1.* Let e be such an emitter. By the choice of b₂, φ_e(s) > 2b₂ > β. Fix ε > 0 with β + 3ε < φ_e(s) for every slow emitter e with φ_e(s) > 0 (finitely many). By continuity at s, for ρ small enough there is a grid point z before J(P), close to s, with φ_e(z) > β + 2ε. By convergence at z and since counts do not decrease, C_n(e) ≥ C(e) at time z ≥ T^{β+ε} for large T. For ρ small (ρ < ε/2, say) this exceeds p₂, p₃ and q₁ (of size exponent at most β + ρ/6) by more than the constant K_e. (This is the referee's repair; ρ is still chosen after κ and before T.) An emitter outputs every large integer up to C(e) − K_e (proof of Lemma P), so e has output p₂, p₃ and q₁ before n. So C_n(p₂) ≥ 5 + m, and by (a), m = 1. At the start of J(p₁q₁), which is after n, C(q₁) ≥ 6, so C(p₁) ≤ 11 − 6 = 5 there, and C_n(p₁) = 5. As in the case |F| = 3, n₂ = n₃ = 5, and y = 3 + 5 + C_n(p₂) + C_n(p₃) + 10 + c ≤ 30 + 14 = 44.
- *m = 0.* We claim that the small pair has no output 19 or 23 by n, except for an event of probability o(1). Let v ∈ {19, 23}. If v is finite, large values do not output it (0.4). If v is infinite, it is a prime emitter outside A₅, so v ∈ F and φ_v(s) = 0. By continuity at s, C(v) ≤ T^{β/2} up to time s + 2ρ for small ρ. By (0.6), at most C(v) + 1 values have a visit with output v up to that time, while the random pair p₂p₃ takes each value with probability at most K·T^{−β+ρ/3}. The sum is o(1). This proves the claim. A small pair with 13 visits by n would have outputs consecutive from 14 with at most one skip, or from 15 with none, and so would contain 19 or 23. So c ≤ 12, and y ≤ 3 + 18 + 7 + 7 + 12 = 47.

In every case y ≤ 47, a contradiction. So **D(s) ≠ A₅ at every good s.**

### 4.3 Sets whose elements are all at most 31

**Lemma B.** Let pq be a product of two large primes with σ ≥ 8 at each of its visits, whose outputs are covered by the emitters and are not 12. Then pq has at most 50 visits.

*Proof.* The emitters are 3, 4, 5, 7, 11 and a set F′ with |F′| ≤ 4, and by (E1) each f ∈ F′ covers at most two integers up to 168 that are not covered by {3, 4, 5, 7, 11}. Suppose that pq has 51 visits, and let t = σ₁ ∈ [8, 18]. Exactly σ₅₁ − t ≤ 18 − t integers in [3 + t, y₅₁] are not outputs, and y₅₁ ≥ 53 + t. Every integer in I_t = [3 + t, 53 + t] that is not covered by {3, 4, 5, 7, 11}, or is 12, is not an output unless F′ covers it. So the number of such integers in I_t is at most 18 − t + 8. For every t ∈ [8, 18], I_t contains [21, 61], and the integers in [21, 61] not covered by {3, 4, 5, 7, 11} are the 15 numbers 23, 26, 29, 31, 34, 37, 38, 41, 43, 46, 47, 53, 58, 59, 61; and 15 > 26 − t for t ≥ 12. For t ≤ 11, I_t ⊇ [14, 61], which contains also 17 and 19, and 17 > 26 − t for t ≥ 10. For t ≤ 9, I_t ⊇ [12, 61], which contains also 12 and 13, and 19 > 26 − t. (Part (e) of the program lists the counts for each t; the longest history it finds has 40 visits.) ∎

Let D(s) be one of the sets of Proposition 1″ other than B₁, A₅, and suppose that all its elements lie in **S₀ = {3, 4, 5, 7, 11, 13, 17, 19, 22, 23, 26, 29, 31}** (this includes the sets in which x ∈ S₀). Apply Lemma 7 at s with k = 3 and three different sizes b₁, b₂, b₃ with sum s, such that all b_i and b_i + b_j are good, and Lemma 7 (a) at the points b_i + b_j to the pairs. By Lemma P each prime and each pair has at least k(s) ≥ 5 visits at the start n of J (each set contains 3, 4, 5, 7 and a prime 17, 19 or 23). By §4.1 σ ≥ 8 at every visit of a pair, so by Lemma B each pair has at most 50 visits by n, and each prime has at most 9. So

    y = 3 + Σ C_n(p_i) + Σ C_n(p_ip_j) ∈ [3 + 30, 3 + 27 + 150] = [33, 180],

and y, …, y + r(s) − 1, with r(s) ≥ 6, are covered by D(s). Let

    U = the primes in [37, 181] together with 2p for the primes 37 ≤ p ≤ 89.

No element of S₀ divides an element of U: a prime ≥ 37 has no divisor in S₀; 2p with p ≥ 37 is not a multiple of 4, of an odd prime below 37, or of 22 or 26. Consecutive elements of U differ by at most 6, the least is 37 and the largest 181. So every interval [y, y + 5] with 32 ≤ y ≤ 180 contains an element of U, which is not covered by D(s). This is a contradiction. (Part (f) of the program lists U. Without the bound 180 this would fail: for example 182, …, 190 are covered by {3, 4, 5, 7, 11}.)

### 4.4 Sets with an element larger than 31

By Proposition 1″ the remaining sets are those of size 8 or 9 in which the further element x is an integer g ≥ 32. Such g covers no number ≤ 31, and at most one number of any run of at most 9 consecutive numbers. We use the sizes and the order in time of §4.2 (p₁ near s, p₂ and p₃ small, auxiliary pairs after the triple), and in addition Lemma N for the near pairs p₁p_i, and Lemma 7 at the good sizes s′ = s − b₃ and s − b₂ of the near pairs. The facts we use are:

- (F1) C_n(p₁) ≥ r(s) (Lemma N (i)) and C_n(p₁) ≤ 9 − #(slow emitters) (Lemma K).
- (F2) For i = 2, 3: at the start of J(p_iq_i), after n, C(p_i) + C(q_i) = σ ∈ Σ(D(s)) (the σ of Proposition 1″) and C(q_i) ≥ r(s), as q_i is near s. So C_n(p_i) ≤ max Σ(D(s)) − r(s). Also C_n(p_i) ≥ k(s) (Lemma P).
- (F3) Near pairs: the first r(s′) ≥ 6 visits of p₁p_i are consecutive from 3 + σ′, with σ′ ≤ C_n(p₁) + C_n(p_i) (Lemma 7 at s′; |D(s′)| ≥ 6 by §§4.1–4.2); all outputs by n are covered by D(s) and are not 12 (Lemma N (ii)); and n_i ≥ r(s) (Lemma N (i)).
- (F4) The small pair: (σ_β, r(β)) is one of the pairs listed after Proposition 1″, with σ_β ≤ C_n(p₂) + C_n(p₃); its first r(β) ≥ 6 outputs are consecutive and come before n; all its outputs are covered by the emitters and are not 12; σ ≤ C_n(p₂) + C_n(p₃) at its visits up to n; and c ≥ max(k(s), r(β)) (Lemma P).

**(a) D(s) = {3, 4, 5, 7, 19, w, 23, g}, σ = 15.** By (F2), C_n(p₂), C_n(p₃) ≤ 15 − 8 = 7. So σ_β ≤ 14, and by Proposition 1″ at β, D(β) is A₆ (σ_β ∈ {12, 13}) or {3, 4, 5, 7, 17, 19, 22} (σ_β = 13). In each case the first six outputs of p₂p₃ are 15, …, 20 or 16, …, 21, which contain 17. So 17, a prime, is an output of a product of two large primes, hence infinite, hence an emitter; it is not in D(s), so it is slow.
- If w = 22, then 11 ∉ D(s) is slow, and by Lemma K (8 + #slow ≤ 9) it is the only slow emitter. This contradicts that 17 is slow.
- If w = 11, then 17 is the only slow emitter, and k(s) ≥ 7 (3, 4, 5, 7, 11, 19, 23). If g were prime, it would be a fast emitter, k(s) = 8 and σ ≥ k + r = 16; so g is not prime. By (F1), C_n(p₁) = 8, and by (F2) and Lemma P, C_n(p₂) = C_n(p₃) = 7. In (F3), σ′ ≤ 15, so 3 + σ′ ≤ 18. Not covered by D(s) in [11, 26]: 12, 13, 17, 26. The only run of six covered by D(s) that starts in [11, 18] starts at 18. So σ′ = 15, σ stays 15, the outputs are 18, …, 25, and 26 is not covered: n₂ = n₃ = 8. In (F4) the outputs start at 15 or 16 with σ ≤ 14, so with at most two skips; they are covered by the emitters 3, 4, 5, 7, 11, 17, 19, 23 and possibly g. Not covered by these eight in [15, 31]: 26, 29, 31. So the last output is at most 30, and c ≤ 30 − 2 − 12 = 16. With c ≥ 7,

      y = 3 + 8 + 7 + 7 + 8 + 8 + c = 41 + c ∈ [48, 57].

  Not covered by {3, 4, 5, 7, 11, 19, 23} in [48, 64]: 53, 58, 59, 61, 62. A run of eight starting in [48, 57] contains at least two of them, except those starting at 48, 49, 50, which contain only 53. Then g must cover 53, so g = 53, which is prime. This is a contradiction.

**(b) D(s) = {3, 4, 5, 7, w, 23, z, g}, σ ∈ {17, 18}.** Not covered by D₀ = {3, 4, 5, 7, w, 23, z} in [11, 31]: 12, 17, 19, 29, 31, together with 11 if w = 22 and 13 if z = 26; g covers none of them.

- *Near pairs.* In (F3), 3 + σ′ ≤ 21, and the only runs of six covered by D(s) starting in [11, 21] start at 20 and 21. So σ′ ∈ {17, 18}, and C_n(p₁) + C_n(p_i) ≥ 17. If σ′ = 17 the outputs are 20, …, 28, then 29 is not covered, so either the pair stops (n_i ≤ 9) or 29 is skipped (σ = 18) and the next output 30 is followed by 31, not covered (n_i ≤ 10). If σ′ = 18, the outputs are 21, …, 28 (n_i ≤ 8). So 8 ≤ n_i ≤ 10, and n_i ≤ 9 unless C_n(p₁) = C_n(p_i) = 9.
- *Lower bound.* With C_n(p₁) ≤ 9, the condition C_n(p₁) + C_n(p_i) ≥ 17 gives Σ C_n(p_i) ≥ 25, and Σ C_n(p_i) ≥ 26 if C_n(p₁) = 8. With n_i ≥ 8 and c ≥ r(β) ≥ 6, y ≥ 3 + 25 + 16 + 6 = 50.
- *Runs.* Below we show y ≤ 79. The runs of eight starting in [50, 79] that contain at most one number not covered by D₀ start at 50 (only 53) and 63 (only 67) (part (g) of the program; by hand: the numbers not covered by D₀ in [50, 86] are 53, 58, 59, 61, 62, 67, 71, 73, 74, 79, 82, 83, 86, and only the gaps 53 → 58 and 62 → 67 → 71 leave room for a run of eight with one of them inside). So y = 50 and g = 53, or y = 63 and g = 67.
- *y = 50.* This needs C_n(p₁) = 9 and c = 6. Then no emitter is slow, so w = 11 (otherwise 11 is slow), and k(s) ≥ 7 (3, 4, 5, 7, 11, 23, 53), so c ≥ 7. Contradiction.
- *No slow emitter other than 11.* (This holds if w = 22, by Lemma K, and it is one of the two cases if w = 11.) Then the emitters are among 3, 4, 5, 7, 11, 23, z, g. In (F4), not covered by these in [15, 31]: 17, 19, 29, 31. The only runs of six covered by them starting in [15, 21] start at 20 and 21, so σ_β ∈ {17, 18}, and as for the near pairs the small pair has c ≤ 10. So y ≤ 3 + 27 + 20 + 10 = 60 < 63, and y = 63 is impossible.
- *w = 11 and one slow emitter f.* By (F1), C_n(p₁) = 8, so C_n(p₂) = C_n(p₃) = 9, σ ≤ 17 for the near pairs, n_i ≤ 9, and y ≤ 3 + 26 + 18 + c = 47 + c. The emitters are among 3, 4, 5, 7, 11, 23, z, g, f. *The small pair has c ≤ 32.* Let y_c be its last output by n; then c = y_c − 2 − σ_c ≤ y_c − 14, and exactly σ_c − σ_β ≤ 18 − σ_β integers in [3 + σ_β, y_c] are not outputs, where 3 + σ_β ∈ [15, 21]. Suppose y_c ≥ 47. The seven numbers 29, 31, 34, 37, 38, 41, 43 lie in [21, 46] and are not covered by {3, 4, 5, 7, 11, 23, z}; f covers at most one of them (no two of them are e and 2e) and g at most one (g ≥ 32 and 2g ≥ 64). So at least five are not outputs, σ_β ≤ 13, and 17, 19 also lie in the range. Now among the ten numbers 17, 19, 29, 31, 34, 37, 38, 41, 43, 47, f covers at most two (17 and 34, or 19 and 38) and g at most one, so at least seven are not outputs, against σ_c − σ_β ≤ 6. So y_c ≤ 46, c ≤ 32 and y ≤ 79. By the list of runs, y = 63 and g = 67 (y = 50 is excluded as above, since here C_n(p₁) = 8 gives y ≥ 51). Then c ≥ 16. We treat this case last.

**r = 9: D(s) = {3, 4, 5, 7, 11, 23, 29, z, g}, σ = 18.** No emitter is slow, the emitters are the elements of D(s) (E3, E4), and k(s) = 9. By (F1) and (F2), C_n(p_i) = 9 for i = 1, 2, 3. Not covered by D(s) in [11, 31]: 12, 17, 19, 31, and 13 if z = 26. In (F3) and (F4) the runs of six start at 20 or 21, so the outputs are at most 20, …, 30 and then (after skipping 31) 32, 33, followed by 34, which is covered only if g = 34; in that case 35, 36 follow and then 37, not covered. So n_i ≤ 16 and c ≤ 16 (and ≤ 13 if g ≠ 34). So y ∈ [3 + 27 + 18 + 9, 3 + 27 + 32 + 16] = [57, 78]. Every run of nine starting in [57, 78] contains at least two numbers not covered by {3, 4, 5, 7, 11, 23, 29, z} (part (g) of the program; by hand, the numbers not covered in [57, 86] are 59, 61, 62, 67, 71, 73, 74, 79, 82, 83, 86, with gaps at most 5), and g covers at most one. Contradiction.

**The last case.** So far we have shown: at every good point, D(s) is not one of the sets of Proposition 1″, except possibly R = {3, 4, 5, 7, 11, 23, z, 67} (z ∈ {13, 26}) with one slow emitter f and y = 63. Suppose D(s) = R. Then β is a good point, so D(β) is R or R′ (the other choice of z) as well, and σ_β ∈ Σ(D(β)) ⊆ {17, 18}. So the small pair starts at 20 with at most one skip, or at 21 with none. Not covered by {3, 4, 5, 7, 11, 23, z, 67} in [20, 34]: 29, 31, 34, and f covers at most one of them (two of them would be e and 2e). So the last output is at most 33, and c ≤ 33 − 2 − 17 = 14. Then y ≤ 47 + 14 = 61 < 63. Contradiction.

By Proposition 1″ and §§4.1–4.4, no good point exists. But almost every point is good. So 12 is infinite. ∎

## 5. Computation (not used in the proof)

`python3 compute/check_a124056_twelve.py` (about 6 seconds, 24 MB) prints: (a) for s = 4, …, 9, the number of sequences of Step 3 of Lemma Z without an output in 𝒱 and without the output 12 (zero); (b) the sets D(s) and sums σ that pass the conditions of Proposition 1″, with further elements up to 29 and any number of larger ones (38 records, 58 when the sums are listed separately; all are contained in the table of Proposition 1″, whose rows may overlap), and the pairs (σ, r); (c) the histories of 2q in case B₁ (none); (d) the lists for case A₅ (near pairs at most 7 visits, or 5 if σ stays 11; the small pair at most 8, 11, 14, 16 for |F| = 0, 1, 2, 3, and at most 8 without the outputs 19 and 23; the runs of five); (e) the counts of Lemma B for each t, and the longest pair history found by search (40 visits, with F′ = {13, 17, 19, 23}); (f) the set U, its largest gap and the check that no element of S₀ divides an element of U; (g) the lists of §4.4; (h) the first 2·10⁵ terms, where 12 occurs 641 times, and a check of the formula 3 + C(p) + C(2p), with the counts including the current term, at 13712 visits of 2p with p ≥ 37 prime (no mismatch). The proof does not need these lists: each is checked by hand in §§1, 3 and 4.

The proof gives no rate.

## 6. Where an error would matter most

1. §1: Lemma Z for s = 9 uses that 12 is not an output. §2: the family of values contains all emitters.
2. Proposition 1″: the bounds C(q) ≤ 8 if 11 ∉ D(s) and C(q) ≤ 9 − #(slow emitters); the case r = 9 with (E4).
3. §4.1: Lemma N applied to 2q, and that each element of B₁ outputs q before 2q.
4. §4.2: the choice b₂ < ½ min φ_e(s) and its use with the auxiliary pair (q₁, p₁); the case m = 0, where 19 and 23 are not outputs of the small pair.
5. §4.3: Lemma B with σ ≥ 8, which uses that 7 is fast everywhere (§4.1), and the bound y ≤ 180, which keeps the run 182, …, 190 out of range.
6. §4.4: (F2), which fixes C_n(p₂) and C_n(p₃) through the auxiliary pairs with near q_i; in (a), that 17 is an emitter; and the last case, which uses that D(β) is again R or R′, after all other sets have been excluded at every good point.
7. The order of choices: first κ, then ρ (for the finitely many good points used), then T.
