# The values 7 and 8 occur infinitely often in A124056

OEIS A124056 (Quet) is a(1) = 1 and a(t+1) = #{s ≤ t : a(s) | a(t)}: 1, 1, 2, 3, 3, 4, 4, 5, 3, 5, 4, 6, 7, 3, … (In the other files of this repository the sequence is F, with F(0) = 1; so a(n) = F(n−1).) It differs from OEIS A384336 only in that the current term is counted.

**References.** "Note 10", "note 13", "note 17", "note 19" and "note 20" are files in `notes/` of the repository [a384336-lagged-divisor-counting](https://github.com/jacksundaynature/a384336-lagged-divisor-counting):
[10_parent_five.md](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/main/notes/10_parent_five.md),
[13_five_infinite.md](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/main/notes/13_five_infinite.md),
[17_eight_or_twelve_conditional.md](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/main/notes/17_eight_or_twelve_conditional.md),
[19_seven_infinite_reading.md](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/main/notes/19_seven_infinite_reading.md) and
[20_eight_eleven_thirteen.md](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/main/notes/20_eight_eleven_thirteen.md).
The proofs below are to be read together with notes 19 and 20: the facts (0.1)–(0.8), Lemma 1, Lemma 2′, Proposition C and Theorem H are stated and proved there.

| | Statement (A124056) | Status (2026-12-24) |
|---|---|---|
| **Theorem 1** | 7 occurs infinitely often. | hand proof: the proof of note 19 transfers (§2). 1 AI referee (`reviews/ANS-566`: proved). **Lean** (added after the report): `Parent.seven_infinite`, in [a384336-lagged-divisor-counting](https://github.com/jacksundaynature/a384336-lagged-divisor-counting), `lean/Landing/P7Final.lean` |
| **Theorem 2** | 8 occurs infinitely often. | hand proof (§§3–5). Uses Theorem 1 and Proposition C of note 20. 1 AI referee (`reviews/ANS-566`: proved). **Lean** (added after the report): `Parent.eight_infinite`, in [a384336-lagged-divisor-counting](https://github.com/jacksundaynature/a384336-lagged-divisor-counting), `lean/Landing/P8Final.lean` |
| **Lemma 3** | V_N ≥ U_N^{1−o(1)}, without any hypothesis. | hand proof (§3). 1 AI referee (`reviews/ANS-566`: proved) |
| **Theorem 4** (A384336, not A124056) | If 8 occurs only finitely often in A384336, then all but finitely many primes occur exactly five times. | hand proof (§6). Uses the main result of note 19 and Theorem H of note 20. 1 AI referee (`reviews/ANS-566`: proved). It is also Corollary 3 of note 20 |

Theorem 1 is now also proved in Lean (added after the referee's report): the Lean code of the pull request named below, with new proofs of the entry lemmas that depend on the sequence, compiles for A124056 (`lean/Landing/P7Port.lean` and `P7Final.lean` of the a384336 repository). Theorem 2 is also proved in Lean (added later): Lemmas 3, 5 and 6, (4.1), Proposition C of note 20 with Table 1, and §5 are formalized in `lean/Landing/P8Fast.lean` to `P8Final.lean` of the a384336 repository. There is no Lean proof of Theorem 4. That 3, 4, 5 and 6 occur infinitely often in A124056 is proved in Lean (note 10); we use 3, 4 and 5.

**Used later.** `notes/11_nine.md` proves that 9 occurs infinitely often. It uses Theorem 1, Lemma 2′ and Lemma 3. `notes/12_ten.md`, `notes/13_eleven.md` and `notes/14_twelve.md` prove the same for 10, 11 and 12; they use these and Lemma 1. Nothing here depends on them.

**What the referee saw.** OpenAI Codex read this text (`reviews/ANS-566-a124056-seven-eight.md`): Theorems 1, 2 and 4, Lemmas 3, 5 and 6, the transfer of Lemma 2′ and Proposition C, and §5 are proved. It asked for two clarifications of wording, made here after the report: the row for the value 4 in the table of §2, and the words "the rightmost expression in (1)" in §1. The status texts and the references also changed after the report; the proofs did not.
The pull request named below gives the same family of models for its own proof, so the referee may not be independent of the source of the method.

**Whose argument this is.** The method for 7, and the comparison of time intervals and sizes of primes used for 8, are due to **@Valdemar1703**, the author of the pull request [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431), which is about A384336. Note 19 is a paper version of that argument; the Lean file of the pull request compiles, together with our proof of its hypothesis ([record of our build](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/main/records/pr281431-build/README.md)), but it is about A384336 and does not check the transfer in §2. Claude (an AI system made by Anthropic) noticed that the proof transfers to A124056, and found Lemmas 3, 5, 6, the argument of §5 and Theorem 4. Any error in the transfer is ours. No human has checked this text.

## 1. Facts

C_N(x) = #{t ≤ N : a(t) = x}; U, V, Z are the counts of 3, 4, 5. A *visit* of x is a position t with a(t) = x, and its *output* is a(t+1). The letters p, q denote primes.

1 occurs twice and 2 once, and a(t) ≥ 3 for t ≥ 4. The visit t of x is counted in a(t+1). So for t ≥ 4 and a(t) = x

    a(t+1) = 1 + Σ_{d|x} C_{t−1}(d) = 3 + κ·[2 | x] + Σ_{d|x, d≥3} C_{t−1}(d),   with κ = 1.                (1)

**In A384336 the rightmost expression in (1) gives a(t+1) for t ≥ 6, with κ = 2.** (There 1 occurs three times and 2 twice, and the visit t is not counted, so the first equality in (1) does not hold.) So for odd x the two sequences have the same rule. In particular, in A124056:
- the j-th visit of a prime p ≥ 3 outputs j + 2, and a visit t of pq with 3 ≤ p < q outputs 3 + C_{t−1}(p) + C_{t−1}(q) + C_{t−1}(pq);
- the j-th visit of 2q outputs 3 + c_j + j, where c_j is the value of C(q) just before it. (In A384336 it is 4 + c_j + j.)

Facts (0.2), (0.4), (0.5), (0.6) and (0.7) of notes 19 and 20 hold with the same proofs. For (0.5): the j-th visits of 3, 4, 5 output j + 2, j + 3, j + 2, so if C_N(d) ≥ y ≥ 5, then d has delivered every integer in [5, y] at positions ≤ N.

## 2. Transfer of note 19 and of Proposition C

**Theorem 1.** 7 occurs infinitely often in A124056.

*Proof.* The proof in note 19 uses only (0.1)–(0.8), that 3, 4 and 5 are infinite, and the outputs of primes, of products pq of odd primes, and of the fixed values 4, 8, 10, 11, 13 and 14. For primes and for pq nothing changes, by (1). The places where an even value occurs, or the numbers of 1's and 2's, are these:

| Place in note 19 | A384336 | A124056 | Effect |
|---|---|---|---|
| (0.3), (0.5): the j-th visit of 4 | outputs j + 4 | outputs j + 3 | 4 still delivers every integer ≥ 5 exactly once, and by N every y with 5 ≤ y ≤ C_N(4) |
| Lemma 1, for even v | P_N(v) contains 3 + 2 | 2 + 1. A visit t ≤ N − 1 outputs 1 + Σ_{d∣v} C_{t−1}(d) ≤ F_N(v) | same bound |
| Lemma 2 | counts of 1, 2 at most 3 | at most 2 | none |
| Lemma 3, P_N(8) | 5 + V | 3 + V | constant only |
| Lemma 4, P_N(10) | 5 + Z | 3 + Z | constant only |
| Lemma 5, "p ≥ 7" | 2 occurs twice | 2 occurs once, so it is not a prime with four visits | none |
| Lemma 5, P_N(10), P_N(11) | 5 + Z, 3 | 3 + Z, 2 | constant only |
| §5, the output of 14 after the last 7 | 5 + C(7) + C(14) | 4 + C(7) + C(14) | still increases by 1 at each visit |

The rest of the proof is word for word the same. ∎

**Lemma 2′ and Proposition C of note 20** also hold for A124056: they use only primes, products pq, Lemma 1 and (0.7). In the form needed here: *if 8, 11 and 13 are finite, then "V_N ≥ U_N^{1−o(1)} and Z_N ≥ U_N^{1−o(1)}" is false* (α = 1, Table 1). Lemma 2′ holds for every fixed v ≥ 3, by the same induction: C_N(v) ≤ U_N^{1+o(1)}.

## 3. The count of 4 is large

**Lemma 3.** V_N ≥ U_N^{1−o(1)}.

*Proof.* Consider the primes q with 5 ≤ q ≤ U/2. If C_N(q) ≥ 2, the second visit of q outputs 4. There are at most V + 1 such q.
Let C_N(q) ≤ 1. Since 2q ≤ U, 3 has delivered q and then 2q by N. So the first visit of 2q is at a position ≤ N, and there C(q) ∈ {0, 1}. Its output is 3 + C(q) + 1 ∈ {4, 5}. There are at most V + Z + 2 such q. So π(U/2) ≤ 2V + Z + O(1).
Lemma 1 with r = 1 and v = 5 gives π(min(Z, U)) ≤ V + O(1). If Z ≥ U, the claim follows. Otherwise Z ≤ V^{1+o(1)}, and π(U/2) ≤ V^{1+o(1)}. ∎

(In A384336 the first visit of 2q outputs 5 or 6. The count of 6 has no useful upper bound, so this proof does not work there.)

## 4. If 8 is finite

From here to the end of §5 we assume that **8 is finite in A124056**. The sixth visit of a prime outputs 8. So all large primes have at most five visits.

**Lemma 5.** Z_N ≥ U_N^{1−o(1)}.

*Proof.* Let M = min(U, V) and consider large primes q ≤ M/2. If C_N(q) ≥ 3, the third visit of q outputs 5. There are at most Z + 1 such q.
Let C_N(q) ≤ 2. 3 and 4 have delivered q and 2q by N. Let the later one of these two deliveries of 2q be the k-th visit of 2q. So k ≥ 2, c_k = 2, and c_1 ≤ … ≤ c_k are in {0, 1, 2}. We claim that one of the first k visits of 2q outputs 5 or 7. Suppose not. Since 8 is not an output either, c_j + j ∉ {2, 4, 5} for j ≤ k.
- j = 1: c_1 ≠ 1. If c_1 = 2, then c_2 = 2 and c_2 + 2 = 4, a contradiction. So c_1 = 0.
- j = 2: c_2 + 2 ∈ {2, 3, 4}, so c_2 = 1. So k ≥ 3.
- j = 3: c_3 ∈ {1, 2}, so c_3 + 3 ∈ {4, 5}, a contradiction.

So π(M/2) ≤ 2Z + C_N(7) + O(1). Lemma 1 with r = 2 and v = 7 gives π(min(C_N(7), M)) ≤ Z + O(1). If C_N(7) ≥ M, then Z ≥ M^{1−o(1)} at once. Otherwise C_N(7) ≤ Z^{1+o(1)}, and again Z ≥ M^{1−o(1)}. By Lemma 3, M ≥ U^{1−o(1)}. ∎

By Lemmas 3 and 5 and Proposition C, 8, 11 and 13 are not all finite. So **11 or 13 is infinite.** Call it e. By Theorem 1, 7 is infinite. The outputs of the primes 7 and e increase by 1 from visit to visit, so each of the five values 3, 4, 5, 7, e delivers every large integer exactly once, at different positions. Hence:

- **(4.1)** For large p, the visits of p are exactly its five deliveries by 3, 4, 5, 7, e. No other value outputs a large prime.
- **(4.2)** Exactly one of 11 and 13 is infinite, and 17 is finite. (An infinite prime delivers all large integers.)

**Lemma 6.** C_N(14) ≤ C_N(7)^{1+o(1)} as N → ∞.

*Proof.* If 14 is finite, this is clear. Let B be such that 14 outputs no prime ≥ B, by (4.1). The visits of 14 at positions ≤ N − 1 have at least C_N(14) − 1 different outputs in [1, G], with G = 4 + C_N(7) + C_N(14), and none is a prime ≥ B. So C_N(14) − 1 ≤ G − π(G) + B, that is, π(G) ≤ C_N(7) + B + 5. Use (0.7). ∎

## 5. A short time interval in which 7 and e do little

Let T be large. For 1 ≤ x ≤ 2, *time x* is the first position n with U_n ≥ T^x; so U_n = ⌈T^x⌉. Put h = 1/200 and ε = h/100. By Lemmas 2′, 3 and 5, for all large T and all x ∈ [1, 2], at time x

    U_n, V_n, Z_n ≥ T^{x−ε},   and   C_n(v) ≤ T^{x+ε} for 3 ≤ v ≤ 14.                                  (2)

The bounds are uniform in x, because all these positions are ≥ time 1. Let A(n) be the set of products pq of large primes p < q that have a visit up to n. The first visit of pq outputs at most 3 + 5 + 5 = 13. So |A(n)| ≤ T^{x+2ε} at time x.

**A steady interval.** For d ∈ {7, e} let φ_d(x) = log C_n(d) / log T, with n = time x. Both functions are nondecreasing on [1, 2], with values in [0, 2 + ε]. Divide [1, 2] into 200 intervals of length h. The sum over them of the increments of φ_7 and φ_e is less than 5. So there is one of them, [x, x′] with x′ = x + h, in which both increments are at most 5h. (It may depend on T.) Let n, n′ be the times x, x′, and let s = x + h/2 = x + 50ε.

**Classes of primes.** For b > 0 let 𝒫(b) be the set of primes in (T^{b−ε}, T^b]; so |𝒫(b)| ≥ T^{b−2ε}. We use only b with 0.2 ≤ b ≤ s − 0.2. Then b < x − ε, so 3, 4 and 5 have delivered all of 𝒫(b) by n. A visit of p ∈ 𝒫(b) in (n, n′] is then a delivery by 7 or e. The deliveries by d in (n, n′] are among the integers in [T^{φ_d(x)}, T^{φ_d(x′)} + 2]. So if

    [b − ε, b] does not meet [φ_d(x), φ_d(x′) + ε] for d = 7 and d = e,                                  (3)

then no p ∈ 𝒫(b) has a visit in (n, n′], and C(p) has the same value, 3, 4 or 5, for all p ∈ 𝒫(b), throughout (n, n′].

For β ∈ [0.2, 0.4] consider b₁ = β and b₂ = s − β. So b₁ < b₂, as s > 1. For each of the two classes and each d, (3) fails only for β in an interval of length at most 5h + 2ε. In total this is at most 4(5h + 2ε) < 0.11 < 0.2. So we can choose β such that (3) holds for b₁ and for b₂. Let σ = C(p) + C(q) for p ∈ 𝒫(b₁), q ∈ 𝒫(b₂); this is a constant with 6 ≤ σ ≤ 10.

**Three visits.** There are at least T^{s−4ε} products pq with p ∈ 𝒫(b₁), q ∈ 𝒫(b₂), and s − 4ε = x + 46ε. So at least T^{s−5ε} of them are not in A(n). For these, 3, 4 and 5 deliver pq in (n, n′], because pq ≤ T^s ≤ T^{x′−ε}. So the first three visits of pq are in (n, n′], and they output

    3 + σ, 4 + σ, 5 + σ.                                                                                  (4)

**Case e = 11.** Then 13 is finite, so 13 is not in (4), and σ ∈ {6, 7}. So 11 is in (4). Hence C_{n′}(11) ≥ T^{s−5ε} − 1, and φ_11(x′) ≥ s − 6ε. By the choice of the interval φ_11(x) ≥ s − 6ε − 5h > s − 0.1 > b₂. So 11 has delivered all of 𝒫(b₁) and 𝒫(b₂) by n, and σ ≥ 8. This is a contradiction.

**Case e = 13.** Then 11 is finite, so 11 is not in (4), and σ ∈ {9, 10}. So 13 and 14 are both in (4). Hence C_{n′}(13) and C_{n′}(14) are ≥ T^{s−5ε} − 1. By Lemma 6, φ_7(x′) ≥ s − 6ε; and φ_13(x′) ≥ s − 6ε. So φ_7(x) and φ_13(x) are ≥ s − 6ε − 5h > s − 0.1.

Now take p ∈ 𝒫(0.3) and q ∈ 𝒫(s − 0.3 − 8ε). By n, all five values 3, 4, 5, 7, 13 have delivered p and q. So C(p) = C(q) = 5 from n on. The number of these products is at least T^{s−12ε} = T^{x+38ε}, so some pq is not in A(n). Since pq ≤ T^{s−8ε}, all five values deliver pq by n′. So the first five visits of pq are in (n, n′], and they output 13, 14, 15, 16, 17. But 17 is finite. This is a contradiction for large T.

So 8 is infinite. This proves **Theorem 2**. ∎

## 6. A remark on A384336

**Theorem 4.** If 8 is finite in A384336, then all but finitely many primes occur exactly five times.

*Proof.* By note 19, 7 is infinite. So 3, 4, 5 and 7 deliver every large prime, and since 8 is finite, every large prime has four or five visits. Suppose that infinitely many primes have exactly four. If 11 or 13 were infinite, it would deliver every large integer too, and every large prime would have five visits. So 11 and 13 are finite. Then hypothesis H of note 20 holds, and by Theorem H of note 20 no prime has exactly four visits. This is a contradiction. ∎

Note 20 (Corollary 1) has this under the stronger hypothesis that 8, 11 and 13 are all finite. Theorem D of note 17 has the weaker conclusion "infinitely many primes" under the hypothesis that 8 and 12 are finite. Theorem 4 implies both. It does not show that 8 is infinite in A384336.

§§3–5 do not transfer to A384336: Lemma 3 is not known there, and it is false on infinitely many N if 8, 11 and 13 are finite (note 20, Theorem H⁺).

## 7. Computation (not used in the proofs)

`compute/check_a124056.py` computes the first 10⁶ terms (`python3 compute/check_a124056.py`, a few seconds). It checks (1) for all visits of primes, of 2q and of pq, the case list in Lemma 5, and the lists (4). The referee reproduced the counts below with a separate program. They are the numbers of occurrences of the values 3, …, 13 among the first N terms.

| N | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 10⁴ | 149 | 128 | 106 | 109 | 99 | 93 | 98 | 95 | 86 | 81 | 79 |
| 10⁵ | 688 | 578 | 538 | 519 | 476 | 448 | 433 | 424 | 404 | 395 | 366 |
| 10⁶ | 3441 | 2912 | 2669 | 2529 | 2382 | 2261 | 2206 | 2117 | 2030 | 1964 | 1913 |

## 8. Where an error would matter most

1. Theorem 1 is a transfer. The table in §2 must be complete.
2. Lemma 5: the k-th visit of 2q is the later delivery, so c_k = 2 exactly, since C_N(q) ≤ 2.
3. §5: the choice of the interval and of β depends on T. All constants (h, ε, 0.2, 0.4) do not.
4. §5, (3): it uses that all visits of large primes are deliveries, (4.1), and that 7 and e deliver in increasing order.
5. Case e = 13: the last step uses products slightly smaller than T^s, so that 7 and 13 also deliver them by n′.
