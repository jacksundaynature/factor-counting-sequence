# A369713 — 06: Upper bounds for the equal-length layer (L=) and the +1 layer (L+) (self-contained)

Paper proof written by an AI system on 2026-12-05; not machine-checked and not refereed by a human.

## 0. Setting and notation

- P_k: integer partitions of k. x ≤ y iff y is a coarsening of x, i.e. the parts of x can be grouped into blocks
  whose sums are the parts of y. μ is the Möbius function of P_k.
- 𝒩: partitions all of whose parts are ≥ 2 (the empty partition included). For ν, w ∈ 𝒩:
  ν ≤* w iff the parts of ν can be packed into bins of sizes w_1, …, w_r, with each bin's content summing to at
  most its size. Then
      μ_𝒩(ν, w) := μ_P(ν ∪ 1^m, w),   m = |w| − |ν| ≥ 0.
  This is well defined: [ν ∪ 1^m, w] ≅ [ν, w]_𝒩 by deleting the ones, since the ones of an element are
  determined by its non-one parts.
- ℓ(·) is the number of parts. All partitions are written as multisets; "sorted" means non-decreasing.

**Theorem.** Let ν, w ∈ 𝒩 with ℓ(ν) = ℓ(w) = a, where w has no part ≤ 2. Then for every x > 1,

    |μ_𝒩(ν, w)| ≤ x^{a} · C(x)^{|w| − |ν|},   C(x) = 1 + 1/(x − 1) + x².

At x = 1.55 this gives C ≈ 5.22. If instead ℓ(w) = ℓ(ν) + 1, the same bound holds with exponent |w| − |ν| − 2.

## 1. Two vanishing lemmas

**Lemma 1 (support).** If w has no part 1 and ℓ(w) ≥ ℓ₂(x) + 2, where ℓ₂(x) counts the parts ≥ 2 of x, then
μ(x, w) = 0.
Proof. Induction on |[x, w]|. Write x = ν ∪ 1^m.
1. Group the parts of x into the parts of w. At least two parts of w contain no part of ν; each is made of
   ones and has size ≥ 2. So m ≥ 2, and A := ν ∪ {2} ∪ 1^{m−2} satisfies x < A ≤ w with A ≠ w.
2. If y ≥ x has a part of size ≥ 2 that contains no ν-part, then y ≥ A (replace two of its ones by the 2).
   Hence y ≥ x with y ≱ A has ℓ₂(y) ≤ ℓ(ν).
3. From Σ_{[x,w]} μ(·, w) = 0 = Σ_{[A,w]} μ(·, w) we get μ(x, w) = −Σ_{y ∈ (x, w), y ≱ A} μ(y, w).
   Every term vanishes by induction. ∎

**The A-trick** (used throughout). For any A ∈ (x, w] with A ≠ w:
    μ(x, w) = − Σ_{y ∈ (x, w), y ≱ A} μ(y, w).
Same proof as step 3.

**Lemma 2.** If w has no part ≤ 2 and ℓ(w) > ℓ(ν), then μ_𝒩(ν, w) = 0.
Proof.
- If ℓ(w) ≥ ℓ(ν) + 2, this is Lemma 1.
- If ℓ(w) = ℓ(ν) + 1, use the recursion of §4, whose proof uses only Lemma 1. The value −1 occurs only at
  w = ν″ ⊔ (2), which is impossible because w has no part 2. Every other value is minus a sum over bumps ν′ with
  ℓ(w) = ℓ(ν′) + 1 and |ν′| > |ν|. Induct on |w| − |ν|; the base is an empty sum. ∎

## 2. Survivors are unit bumps (equal length)

Let ℓ(ν) = ℓ(w) = a, with w free of parts ≤ 2, and suppose ν ⊔ (2) ≤* w. Take A = ν ⊔ (2) (two ones merged).
Then A ≠ w, because A has a part 2 and w does not. Consider a survivor y ∈ (ν, w) with y ≱ A.
- y has no part made only of ones of size ≥ 2 (Lemma 1, step 2), so ℓ(y) ≤ a.
- By Lemma 1 / Lemma 2 applied to (y, w), a nonzero term needs ℓ(y) ≥ a.
- So ℓ(y) = a. Each part of y contains exactly one ν-part plus e_i ones, so y = ν + e.
- e_i ≤ 1: if e_i ≥ 2, the extra 2 fits next to that ν-part, giving y ≥ A.
Hence μ_𝒩(ν, w) = −Σ μ_𝒩(ν + e, w), over e ∈ {0,1}^a \ 0 (as multisets) with ν + e ≤* w and ν ⊔ (2) ≰* ν + e.

## 3. The forbidden-step criterion

Write q for ν sorted and r = sort(ν + e). Among equal parts it does not matter which are bumped, so take the
bumped ones to be the top of each block of equal values; then r_t = q_t + e_t index-wise.

**Lemma 3 (sharing is irrelevant).** If ν ⊔ {2} packs into the bins ν + e (several items per bin allowed), then
ν packs bijectively into ν + e with some bin of slack ≥ 2.
Proof. Induction on a.
- If every part is 2, the bins have size ≤ 3 and a+1 twos cannot fit. Otherwise let L = max ν ≥ 3.
- An L-item sits alone in its bin β = y_j, since every capacity is ≤ L + 1.
- If p_j = L: remove the pair (L, y_j) and induct.
- If p_j = L − 1 and e_j = 1: let y_{i*} = L + e_{i*} be the own bin of an L-item.
  - If e_{i*} = 1: put L → y_j and L − 1 → y_{i*} (slack 2), and use the identity elsewhere.
  - If e_{i*} = 0: rematch L − 1 ↔ y_{i*}, remove (L, y_j) and induct. ∎

**Lemma 4 (run criterion).** A bijective packing of ν into ν + e with a slack-2 bin exists iff there are k < l
with q_t ≤ r_{t−1} for t = k+1, …, l, and r_l ≥ q_k + 2.
Proof.
- ⇐: put item q_k into bin r_l, and item q_t into bin r_{t−1} for k < t ≤ l. The identity elsewhere.
- ⇒: let item x go to bin b with r_b ≥ q_x + 2. Then b > x, since r_t ≤ q_t + 1. If q_t > r_{t−1} for some
  t ∈ (x, b], the items t..a−1 all exceed r_{t−1}, so they need bins of index ≥ t. Bin b is used by x, so only
  a − t − 1 such bins remain for a − t items. Contradiction. ∎

**Lemma 5 (consecutive sizes).** A run as in Lemma 4 exists iff two bumped parts have sizes p and p + 1.
Proof.
- ⇒: along a run the q's are constant except for +1 jumps just after a bumped index. Rise ≥ 2 needs two jumps;
  the bumped parts producing the first two jumps have sizes p and p + 1.
- ⇐: bump the tops of the p-block and of the (p+1)-block; they form a run with rise 2. ∎

So a step ν → ν + e is **forbidden** iff it bumps two parts of consecutive sizes. Combined with §2:
μ_𝒩(ν, w) = Σ over chains ν = y_0 → … → y_r = w of allowed steps, all inside D(w) := {y : y ≤* w}, of
(−1)^r. D(w) is closed downward under componentwise-smaller sorted vectors, since smaller items fit the same
bins.
**Case ν ⊔ (2) ≰* w** (reproduced in full).
- Let y ∈ [ν, w]. If ℓ(y) < a, some bin of w receives two parts of y, so some other bin of size ≥ 3 is filled by
  ones only. The extra 2 fits there, so ν ⊔ (2) ≤* y ≤* w, a contradiction.
- If ℓ(y) > a, then y ≥ ν ⊔ (2) (a part of y made of ones has size ≥ 2), again a contradiction.
- So ℓ(y) = a and y = ν + e with e_i ≥ 0. Every e_i ≤ 1, since e_i ≥ 2 would host the 2 next to its ν-part.
- No two bumped parts of w over ν have consecutive sizes, by Lemma 5 (⇐) applied to w = ν + d.
- Hence [ν, w] = {ν + e : e ≤ d}, a product-like box. All its elements are allowed single steps from ν,
  because subsets of a non-consecutive bump set are non-consecutive. The chain formula is then exactly the
  Möbius recursion of the box.
- In this case the length condition in the chain formula holds trivially.

## 4. The +1 layer

If ℓ(w) = ℓ(ν) + 1, w is free of ones, and w ≠ ν ⊔ (2): take A = ν ⊔ (2), with A ≤ w because some bin is pure
ones. By Lemma 1, survivors with ℓ₂(y) < ℓ(ν) vanish. The rest are y = ν + e with e ≤ 1 and the same forbidden
rule. So
    μ_𝒩(ν, w) = −1                               if w = ν ⊔ (2),
    μ_𝒩(ν, w) = −Σ_{allowed ν + e ≤* w} μ_𝒩(ν + e, w)   otherwise.

## 5. The involution

Represent a chain by its steps (y_t, E_t), where E_t is the set of bumped block tops (indices in sorted order).
- **Split** a step E with |E| ≥ 2 into ({i}, E ∖ {i}), with i = max E.
- **Merge** consecutive steps ({j}, F) with j > max F when F ∪ {j} is an allowed step from the earlier state.
- **Rule:** scan for the first t where step t merges with step t+1, or step t splits. Merge and split cannot
  both apply at the same t: a merge needs step t to be a singleton, a split needs |E_t| ≥ 2. Prefer the merge at
  equal t.

Facts.
1. Splitting is always allowed.
   - Forbidden is monotone in the bump set.
   - Moving i = max E first keeps the order.
   - Any run for (q + e_i, r) is a run for (q, r), since q ≤ q + e_i componentwise.
   - The intermediate state is componentwise below the final one, so it stays in D(w).
2. Merging back gives the original step, so the operation at position t is an involution.
3. **Interference lemma.** The operation at t does not create an operation at t − 1. This is the only
   non-obvious case: step t−1 = {j}, step t = E with i = max E < j, and {j} ∪ E forbidden from q while
   {i, j} is allowed.
   - By Lemma 5, a step is forbidden iff it bumps two parts of consecutive sizes.
   - E is allowed from q + e_j, and its parts have the same sizes in q as in q + e_j. So no two parts of E have
     consecutive sizes, and the consecutive pair in {j} ∪ E must involve j. Since E < j in sorted order, there
     is some i′ ∈ E with q_{i′} = q_j − 1.
   - Hence q_j − 1 = q_{i′} ≤ q_i ≤ q_j for i = max E.
   - If q_i = q_j, then E bumps the sizes q_j − 1 and q_j, so E is forbidden. Contradiction.
   - So q_i = q_j − 1. Then {i, j} bumps consecutive sizes, so {i, j} is forbidden. Contradiction.
   - The merge direction is safe by monotonicity.
4. The involution changes the number of steps by ±1, so it reverses the sign.

Hence |μ_𝒩(ν, w)| = #F(ν, w), where F(ν, w) is the set of fixed points: chains of **single** moves (each
step bumps one block top) in which every descent "j then i < j" satisfies q_{i+1} = … = q_j = q_i + 1
(taken in the configuration before the j-move). That is, the move drops from the top of a block to the
particle just below that block, which sits exactly one level lower. The descent target is therefore forced.

## 6. The test function

State s = (configuration q, prev = index of the last moved particle, or −1 at the start). Let m(s) be the
number of block tops of q with index > prev. Possible next moves:
- **repeat** prev, if it is still a block top: m′ = m;
- **ascent** to the k-th block top above prev (k ≥ 1): m′ = m − k. Moving index i does not change top-status of
  indices > i;
- **descent** (at most one, forced): m′ ≤ m + 2. Only j−1 and j can become new tops above the target i.
With h(s) = x^{m(s)}:

    Σ_{s → s′} h(s′) ≤ (1 + Σ_{k≥1} x^{−k} + x²) · h(s) = C(x) · h(s).

A chain in F(ν, w) has exactly |w| − |ν| moves. The start has m ≤ a, and h ≥ 1 everywhere. Therefore
#F(ν, w) ≤ x^{a} C(x)^{|w|−|ν|}. For the +1 layer the chains end two units early. ∎

## 7. Checks (not part of the proof)

- The positive count #F(ν, w) equals |μ| on 60 random non-uniform pairs.
- For ν = 2^a, w = v^a: all a ≤ 6, plus a = 7..10 against the chain model.
- Involution property: exhaustive for small (a, n), and 9,000 random walks for a = 5..7.
- Lemma 3 on 16,709 random cases; Lemma 4 on 25,386.
- The true per-step rate for ν = 2^a, w = v^a is y_a^{1/a} ≈ 2.11 at a = 10 (possibly → e). So C ≈ 5.22 is crude.

## 8. What this does not cover

The merge layer ℓ(w) < ℓ(ν), which contains the top value μ_𝒩(ν, (k)). Merges can be removed
exactly up to a crosscut number X (working notes, not included). Assembling R1.H1 then also needs a bound on the signed chain count over
merge-free steps, which may bump by more than one and create new parts. That relation is not transitive.
