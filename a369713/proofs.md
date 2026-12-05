# A369713: partial results (paper proofs, NOT machine-checked, not refereed)

Setting. P_k is the poset of integer partitions of k, y ≥ x iff y is a coarsening of x (obtained by merging
parts). For n = p^k the factorizations of n are the partitions of k, so the Möbius function μ(x, (k)) of the
factorization poset of p^k is μ_{P_k}(x, (k)). 𝒩 is the poset of partitions with all parts ≥ 2, ν ≤* w iff ν
packs into the bins w (ones fill the rest), and μ_𝒩(ν, w) := μ_P(ν ∪ 1^m, w) does not depend on m.

The arguments below are written proofs by an AI system. They were checked numerically on small cases (stated
in each item) but they have NOT been formalised and NOT been read by a human referee.

## 0. Proposition: μ(1^k, (k)) = 0 for k ≥ 3

**Proposition.** For k ≥ 3, μ(1^k, (k)) = 0, i.e. μ vanishes at the prime factorization of p^k.
Proof. Every y > 1^k has a part ≥ 2, so y ≥ A := 2·1^{k−2}, the unique atom. Since k ≥ 3, A ≠ (k). The A-trick
(for A ∈ (x, w], A ≠ w: μ(x, w) = −Σ_{y ∈ (x, w), y ≱ A} μ(y, w), which follows by subtracting
Σ_{[A,w]} μ(·, w) = 0 from Σ_{[x,w]} μ(·, w) = 0) gives μ(1^k, (k)) = −Σ_{y ∈ (1^k, (k)), y ≱ A} μ(y, (k)), an
empty sum. ∎

**Dominant part (numerical only, not proved).** If x has a part L > Σ(other parts), the block containing L is
always identifiable, and [x, (k)] is the "pointed multiset" poset of Mirzavaziri–Yaqubi. Then

    μ(x, (k)) = (−1)^{ℓ−1} (ℓ−1)! / Π c_i!   (c_i = multiplicities of the other parts; ones allowed),

i.e. ± the number of orderings of the non-dominant parts. Checked exactly for all such x at k = 12, 16, 20
(18, 44, 96 cases, 0 failures).

## Addendum 3: PROOF of the support lemma (conjectured from data; see data.md)

Notation: P_k is the integer partitions of k, with y ≥ x iff y is a coarsening of x. For a partition z, ℓ₂(z)
is the number of parts ≥ 2 and ν_z is the multiset of those parts.

**Lemma.** Let x ≤ w in P_k, where w has no part equal to 1 and ℓ(w) ≥ ℓ₂(x) + 2. Then μ(x, w) = 0.
(In the 𝒩 language: μ_𝒩(ν, w) = 0 whenever ℓ(w) > ℓ(ν) + 1.)

**Proof.** Induction on |[x, w]|. Write x = ν ∪ 1^m with ℓ(ν) = ℓ₂(x).

1. Fix a grouping of the parts of x into the parts of w, which exists since x ≤ w. At most ℓ(ν) parts of w
   receive a part of ν, so at least two parts of w are made of ones only. Each has size ≥ 2 because w has no
   part 1. In particular m ≥ 2.
2. Let A = ν ∪ {2} ∪ 1^{m−2}, i.e. x with two ones merged.
   - A ≥ x.
   - A ≤ w: in the grouping of step 1, put the new 2 in place of two ones of a pure-ones part of w.
   - A ≠ w: A has a part 1 unless m = 2, and then ℓ(A) = ℓ(ν) + 1 < ℓ(w).
3. Observation: if y ≥ x has a part of size ≥ 2 that contains no part of ν (in some grouping of x into y), then
   y ≥ A, by the same replacement. Contrapositive: if y ≥ x and y ≱ A, every part of y of size ≥ 2 contains a
   part of ν. Hence ℓ₂(y) ≤ ℓ(ν).
4. Since x ≠ w and A ≠ w, Σ_{y ∈ [x, w]} μ(y, w) = 0 and Σ_{y ∈ [A, w]} μ(y, w) = 0. Because [A, w] = [x, w] ∩ ↑A,
   subtracting gives

       μ(x, w) = − Σ_{y ∈ (x, w), y ≱ A} μ(y, w).

5. Each such y satisfies x < y < w, so [y, w] is smaller. By step 3, ℓ₂(y) ≤ ℓ(ν) ≤ ℓ(w) − 2. Induction gives
   μ(y, w) = 0, hence μ(x, w) = 0. ∎

(The base case is covered: if (x, w) has no y ≱ A, the sum is empty.)

**Consequence for the family.** μ(2^a 1^n, (k)) = −Σ_{x ≤ y < (k)} μ(x, y). Fix a summand y and drop its
ones: μ(x, y) = μ_𝒩(2^a, ν_y), since the ones of y are inert. The lemma kills every y with ℓ₂(y) ≥ a + 2. So

    c_a(n) = − Σ_{ν: Σ⌊ν_i/2⌋ ≥ a, |ν| ≤ 2a+n, ν ≠ (2a+n), ℓ(ν) ≤ a+1} μ_𝒩(2^a, ν),

with O(s^{a+1}/((a+1)! a!)) terms, s = 2a + n. In general, μ(x, (k)) only involves the targets w with at most
ℓ₂(x) + 1 parts ≥ 2.

## Addendum 4: the "one more part" layer, ℓ(w) = ℓ(ν) + 1 (proved; checked numerically for k ≤ 12, 843 cases)

The proof of the lemma gives more. For x = ν ∪ 1^m ≤ w with w free of ones, put A = x with two ones merged.
Whenever ν ⊔ (2) packs into w (that is, A ≤ w) and w ≠ ν ⊔ (2):

    μ(x, w) = − Σ_{y ∈ (x, w), y ≱ A} μ(y, w).

Take ℓ(w) = ℓ(ν) + 1. A ≤ w holds automatically, since some part of w is pure ones. The terms with
ℓ₂(y) < ℓ(ν) vanish by the lemma. The remaining y have exactly one ν-part in each part ≥ 2, so y = (ν + e) ∪ 1^j.
Here e_i ≤ 1, because e_i ≥ 2 would host the extra 2. In 𝒩-terms:

    μ_𝒩(ν, w) = −1                                          if w = ν ⊔ (2),
    μ_𝒩(ν, w) = − Σ_{ν′ ∈ B(ν), ν′ ≤* w} μ_𝒩(ν′, w)          otherwise (ℓ(w) = ℓ(ν)+1).

Here B(ν) = {ν + e : e ∈ {0,1}^{ℓ(ν)} \ {0}, ν ⊔ (2) does not pack into ν + e}, taken as a set of partitions.
So the (a+1)-part layer of the support is a finite "unit-bump" transfer system. The few-part layer
ℓ(w) ≤ ℓ(ν), where the Fibonacci-type values live (a = 2: ±F_{v−1}), is not covered by this argument.
Verification: support lemma and recursion exact for all ν, w with |w| ≤ 12.

## Addendum 5: the 2-saturated reduction (proved; checked for |w| ≤ 14, 544 cases)

For w free of 1s with 2^{a+1} ≤* w and w ≠ 2^{a+1}, the A-trick with A = 2^{a+1} gives

    μ_𝒩(2^a, w) = − Σ { μ_𝒩(ν′, w) : ν′ ≠ 2^a, ν′ ≤* w, Σ⌊ν′_i/2⌋ = a }.

Reason: a survivor y ≱ A has no pure-ones bin, and 2^{a+1} must not pack into it, so Σ⌊·/2⌋ ≤ a. Together with
y ≥* 2^a this forces equality. So the survivors are "2-saturated": parts 2t_i + δ_i with δ_i ∈ {0, 1},
t_i ≥ 1, Σt_i = a. For the balanced targets (v^a) these are partitions of a into parts ≤ ⌊v/2⌋, with optional
+1 marks, packing into a bins of v.
The data give f_{2^a}((6^a)) = Catalan C_a; I reproduce 1, 2, 5, 14 for a = 1..4. Proving it would mean
evaluating μ_𝒩(ν′, (6^a)) on this small family. Not done.

## Addendum 6: THEOREM — μ(2^a 1^{4a}, (6^a)) = Catalan C_a, and the full balanced-6 column (proved)

Notation: 𝒩 is the poset of partitions with parts ≥ 2, ν ≤* w iff ν packs into the bins w (ones fill the rest).
Recall μ_𝒩(ν, w) = μ_P(ν ∪ 1^m, w).

**Lemma 2.** If w has no part ≤ 2 and ℓ(w) = ℓ(ν) + 1, then μ_𝒩(ν, w) = 0.
By the +1-layer recursion (addendum 4), μ = −1 only when w = ν ⊔ (2), which is impossible here. Otherwise μ is
minus a sum over unit bumps ν′ of the same length, still with ℓ(w) = ℓ(ν′) + 1. Induct on |w| − |ν|: the
recursion ends in empty sums.
Together with the support lemma: **for w without parts ≤ 2, μ_𝒩(ν, w) ≠ 0 only if ℓ(w) ≤ ℓ(ν).**

**Lemma 3 (parts 6 and 5 in bins of 6).**
- μ_𝒩(6 ⊔ ν, 6^{a+1}) = μ_𝒩(ν, 6^a).
- μ_𝒩(5^e ⊔ ν, 6^{a+e}) = 0 for e ≥ 2, and = −μ_𝒩(ν, 6^a) for e = 1.
Reason: in any y between them, each part containing a 6 or a 5 of ν is a whole bin, of size 6, or 5 (+1). No
other part of ν can join it, because parts are ≥ 2. So the interval is (chain of the s ∈ {0..e} bins with
5 → 6) × [ν, 6^a]. The chain has Möbius 1, −1, 0 for e = 0, 1, ≥ 2.

**Theorem.** For ν = 4^d 3^b 2^c with a = b + c + d:

    μ_𝒩(4^d 3^b 2^c, 6^a) = (−1)^b · C(a+c, b) · T(c+d, c),   T(n, k) = C(n+k, k)(n−k+1)/(n+1)

(Catalan's triangle). In particular **μ(2^a 1^{4a}, (6^a)) = T(a, a) = C_a.**

Proof.
1. **A-trick.** For ν ∈ {2,3,4}^a, ν ⊔ (2) packs into 6^a (a part ≤ 4 takes the extra 2), and A = ν ⊔ (2) ≠ 6^a.
   So μ(ν, 6^a) = −Σ μ(y, 6^a) over y ∈ (ν, 6^a) with y ≱* A.
2. **Shape of the survivors.** Such a y has no pure-ones bin, so ℓ(y) ≤ a. By Lemma 2 and the support lemma,
   nonzero terms need ℓ(y) ≥ a. So y = ν + e, one part of ν per part of y, with every e_i ≤ 1 (e_i ≥ 2 would
   host the extra 2).
   - Write x₂, x₃, x₄ for the numbers of bumped 2s, 3s and 4s. Then y has 2^{c−x₂}, 3^{x₂+b−x₃}, 4^{x₃+d−x₄} and
     5^{x₄}.
3. **Survivor criterion.** ν ⊔ (2) packs into y iff (x₂ ≥ 1 and x₃ ≥ 1) or (x₃ ≥ 1 and x₄ ≥ 1).
   - "If": in the first case, put a 3 into the 3-bin of a bumped 2 and two 2s into the 4-bin of a bumped 3. In the
     second, put a 4 into the 4-bin of a bumped 3 and 3 + 2 into the 5-bin of a bumped 4.
   - "Only if", case x₃ = 0: the 4s fill all 4- and 5-bins (there are exactly d of them). The remaining b + c + 1
     items then need b + c bins of size ≤ 3, which hold one item each.
   - "Only if", case x₂ = x₄ = 0 (only 3s bumped): the 4s use d of the 4-bins and the 3s use the rest of the
     4-bins and all 3-bins. The c + 1 twos then have only c bins of size 2.
4. **Recursion.** With V = μ(·, 6^a) evaluated by Lemma 3 on the 5s:

       F(c, b, d) = − Σ_{(x₂, x₄) ≠ 0, x₄ ≤ 1} (−1)^{x₄} F(c − x₂, b + x₂, d − x₄) − Σ_{x₃ ≥ 1} F(c, b − x₃, d + x₃).

   In the x₄ = 1 terms the 5 is removed and a drops by 1; x₄ ≥ 2 terms vanish. This is a recursion upwards (the
   bumps increase |ν|), with F(0, 0, 0) = 1.
5. **The closed form satisfies it.** Put Φ(p, q, r) = Σ F(c, b, d) p^c q^b r^d. The claimed F is the signed count
   of words in X^{c+d} Y^c F^b whose X/Y-subword is a ballot path. Hence Φ = (1+q)^{−1} u / (1 − r u/(1+q)) with
   u = C(p/(1+q)²) (Catalan GF, u = 1 + σu²). The recursion becomes

       Φ + p/(q−p)·(Φ − Φ|_{q=p}) − r/(q−p)·(qΦ − pΦ|_{q=p}) + q/(r−q)·(Φ − Φ|_{r=q}) = 1,

   where Φ|_{q=p} = 1/(1−r) because C(p/(1+p)²) = 1 + p. The numerator of the left side minus 1 reduces to 0
   modulo (1+q)²u − (1+q)² − pu², which was checked exactly by polynomial remainder in sympy. Hence F satisfies
   the recursion and agrees with μ.
6. **Checks.** Brute force agrees for every ν ∈ {2..6}^a with a ≤ 4 . The recursion with the
   closed form was checked for c, b, d ≤ 11 (1727 cases).

**Remark (duality).** The measured formula μ(2^a, 6^i 5^j 4^k) = (−1)^j C(a+i, j) Ballot(i+k, i) is the
same expression: parts 2, 3, 4 in bins of 6 correspond to bins 6, 5, 4 holding parts 2. A proof of that version
along the same lines (A-trick, survivor criterion, GF) looks routine.

## Addendum 8: bins of size v (general), exact recursion; v = 7; growth rates

**Generic exact recursion** for μ_v(ν) := μ_𝒩(ν, v^a), a = ℓ(ν), uniform bins of size v ≥ 3 :
- a part v is inert;
- a part v−1 gives a factor −1, and two or more of them give 0 (Lemma 3 generalised: such parts sit alone in a
  bin, so the interval is a chain times the rest);
- otherwise some part is ≤ v−2, so the A-trick applies, and by Lemma 2 + support the survivors are y = ν + e,
  e ∈ {0,1}^a, with ν ⊔ (2) not packing into y. Hence μ_v(ν) = −Σ_{such y} μ_v(y).
The packing test is done by brute force inside the recursion, so this is a proved algorithm for all v. It agrees
with brute-force Möbius on all 225 cases (v, a) ∈ {(7,2), (7,3), (8,2), (8,3), (9,2)}, ν ∈ {2..v}^a.
