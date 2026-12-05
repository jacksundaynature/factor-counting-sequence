# A369713: upper bounds (equal-length and +1 layers; two-part cores; fixed number of parts). Self-contained.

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
**Case ν ⊔ (2) ≰* w**.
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

The merge layer ℓ(w) < ℓ(ν), which contains the top value μ_𝒩(ν, (k)). A crosscut identity removes merges
exactly, up to a crosscut number X. Assembling R1.H1 then also needs a bound on the signed chain count over
merge-free steps, which may bump by more than one and create new parts. That relation is not transitive.

## 9. The assembly lemma (the top value through unit-bump walks)

Fix k. For y ∈ 𝒩 with |y| ≤ k, call y **terminal** if k − |y| ≤ 1. For nonterminal y, A := y ⊔ (2) satisfies
A ≤* (k), and A ≠ (k) unless y = ∅ and k = 2 (excluded below).

By the A-trick (§1), μ_𝒩(y, (k)) = −Σ_{z ∈ (y, (k)), z ≱* A} μ_𝒩(z, (k)). Split the survivors z:
- (i) **unit bumps**: z = y + e with e ∈ {0,1}^{ℓ(y)} ∖ 0, as multisets. These are survivors exactly when no two
  bumped parts have consecutive sizes (§3, Lemmas 3–5). The proof of Lemmas 3–5 does not use the target, only
  y ⊔ (2) ≰* z.
- (ii) all other survivors ("merged survivors"). Define M(y) := Σ_{z merged survivor} μ_𝒩(z, (k)).

So μ_𝒩(y, (k)) = −Σ_{allowed unit bumps z} μ_𝒩(z, (k)) − M(y).

**Lemma 9.1 (assembly).** For every ν ∈ 𝒩 with |ν| ≤ k,

    μ_𝒩(ν, (k)) = − Σ_{y nonterminal} W(ν, y) M(y) + Σ_{z terminal} W(ν, z) μ_𝒩(z, (k)),

where W(ν, y) = Σ over chains ν = y_0 → ⋯ → y_r = y of allowed unit bumps, with every y_i nonterminal for
i < r and |y_r| ≤ k, of (−1)^r.
Proof. Unroll the previous identity from ν upwards. Each unit bump increases |·| by ≥ 1, so the process stops at
terminal states. ∎

**Lemma 9.2.**
- (a) For nonterminal y: |W(ν, y)| ≤ x^{ℓ(ν)} C(x)^{|y| − |ν|}.
- (b) For terminal y: |W(ν, y)| ≤ 2^{ℓ(ν)} x^{ℓ(ν)} C(x)^{|y| − |ν|}.
Proof.
- (a) All states of a chain ending at a nonterminal y lie in D′ := {z : |z| ≤ k − 2}, the intermediates by
  definition and the endpoint because it is nonterminal. D′ is closed under componentwise decrease. The
  involution of §5 keeps every new intermediate componentwise below the final state, so it stays in D′, and §6
  applies unchanged.
- (b) The set of allowed states is NOT down-closed when the endpoint is terminal. Intermediates must lie in D′,
  but the endpoint has size k − 1 or k. A split of the last step could produce a terminal intermediate, which is
  not allowed. Instead write
  W(ν, y) = −Σ_{y′} W(ν, y′), over nonterminal y′ with y′ → y an allowed unit bump. Each W(ν, y′) obeys (a).
  The number of such y′ is ≤ Π_v (m_v + 1) ≤ 2^{ℓ(y)}, where m_v is the multiplicity of the value v in y
  (choose how many parts of each value were bumped). And |y′| ≤ |y| − 1. ∎

Consequence: if |M(y)| ≤ B^k for all nonterminal y and |μ_𝒩(z, (k))| ≤ B^k for all terminal z, then
|μ_𝒩(ν, (k))| ≤ 2 p(k) 2^{ℓ(ν)} x^{ℓ(ν)} C(x)^k B^k, where ℓ(ν) ≤ k/2. (Checked numerically for all ν at
k ≤ 18.)

Other places in §§2–6 that use a constraint set: the equal-length layer ({y : y ≤* w}) and the +1 layer
({y : y ≤* w}, with the base case w = y ⊔ (2) reached by an allowed step). Both are down-closed, and no state
distinction between intermediates and endpoints is made there. So only Lemma 9.2 needed the correction.

## 10. The 2-bin lemma

**Lemma 10.1.** For s ≥ 3 and every ν ∈ 𝒩,

    μ_𝒩(ν, (s, 2)) = − μ_𝒩(ν, (s)) + [2 ∈ ν] · μ_𝒩(ν ∖ {2}, (s)).

Conventions: μ_𝒩(ν, t) = 0 if ν ≰* t, and μ_𝒩(∅, (s)) = μ(1^s, (s)), which is 0 for s ≥ 3.

Proof. Induction on |[ν, (s,2)]|.
- If ν = (s,2), both sides equal 1.
- If ν = (s), both sides equal −1, since (s) ⋖ (s,2) and 2 ∉ ν.
- Otherwise use μ(ν, t) = −Σ_{y ∈ (ν, t]} μ(y, t) with t = (s,2), and the induction hypothesis for every
  y ∈ (ν, (s,2)]. (At the top y = (s,2) the formula gives −0 + μ((s),(s)) = 1.) This gives

      μ(ν, (s,2)) = Σ_{y ∈ (ν,(s,2)]} μ(y, (s)) − Σ_{y ∈ (ν,(s,2)], 2 ∈ y} μ(y ∖ 2, (s)).

- First sum: a term is nonzero only if y ≤* (s), and every y ≤* (s) lies in (ν, (s,2)]. So the first sum is
  Σ_{y ∈ (ν,(s)]} μ(y,(s)) = −μ(ν,(s)). This uses the column relation, valid since ν ≠ (s). If ν ≰* (s), both
  sides are 0.
- Second sum: put z = y ∖ 2. Then y ↦ z is a bijection onto the z with z ⊔ 2 ∈ (ν, (s,2)], and a term is nonzero
  only if z ≤* (s). For z ≤* (s), z ⊔ 2 ≤* (s,2) holds automatically. Moreover z ⊔ 2 ≥* ν iff:
  - z ≥* ν, when 2 ∉ ν: a bin of size 2 holds only ones or a part 2;
  - z ≥* ν ∖ 2, when 2 ∈ ν: put ν's 2 into the added 2-part, or, if ν's 2 sits elsewhere, z ≥* ν already.
- Hence the second sum is:
  - Σ_{z ∈ [ν,(s)]} μ(z,(s)) = 0 when 2 ∉ ν (column relation; ν ≠ (s); empty if ν ≰* (s));
  - Σ_{z ∈ [ν∖2,(s)], z ≠ ν∖2} μ(z,(s)) = −μ(ν∖2,(s)) when 2 ∈ ν. Here z = ν ∖ 2 is excluded because
    y = ν is excluded, and ν ∖ 2 ≠ (s) since ν ≠ (s,2). The case ν ∖ 2 = ∅ uses the column relation of
    [1^s, (s)] in P_s.
- Combining the two sums gives the claim. ∎
Remarks:
- s ≥ 3 is needed. For s = 2 the case ν = (2) fails.
- The analogous statement for multi-bin w that already contains a 2 is false. Example: ν = (3), w = (6,2):
  μ((3),(6,2,2)) = 0, while −μ((3),(6,2)) = −1. The proof breaks at ν = w.
- Checked: all ν with |ν| ≤ s+2, s ≤ 12.

## 11. Theorem: two-part cores

**Theorem 11.1.** There is a polynomial P such that for all integers p ≥ q ≥ 2 and m ≥ 0,

    |μ((p, q) ∪ 1^m, (p+q+m))| ≤ P(p+q+m) · C(x)^m,   C(x) = 1 + 1/(x−1) + x²  (C(1.55) ≈ 5.22).

Proof. Write ν = (p, q), f(m) := μ_𝒩(ν, (|ν| + m)) and k = |ν| + m.
1. **Support decomposition.** μ(x, (k)) = −Σ_{x ≤ u < (k)} μ(x, u). For u = w ∪ 1^j with w ∈ 𝒩,
   μ(x, u) = μ_𝒩(ν, w): the ones of u are inert. By Lemma 1, terms with ℓ(w) ≥ 4 vanish. So
   f(m) = −Σ_{w: ν ≤* w <* (k), ℓ(w) ≤ 3} μ_𝒩(ν, w).
2. **ℓ(w) = 3.** By §4 and §5–6, |μ_𝒩(ν, w)| ≤ x² C^{|w|−|ν|} ≤ x² C^m.
3. **ℓ(w) = 2, no part ≤ 2.** By the Theorem (§0, §5–6), |μ_𝒩(ν, w)| ≤ x² C^m.
4. **ℓ(w) = 2, w = (s, 2).** If s ≥ 3, Lemma 10.1 gives μ_𝒩(ν, w) = −f(s − |ν|) + [q = 2](−1)^{s−p}[p ≤ s],
   with s − |ν| ≤ m − 2. The case w = (2,2) forces ν = w, so the value is 1.
   Here μ_𝒩((p), (s)) = (−1)^{s−p}. For a one-part core the only A-trick survivor (A = (p) ⊔ (2)) is (p+1):
   (p+j) for j ≥ 2 contains A, and pure-ones parts give ≥ A. So μ((p), (s)) = −μ((p+1), (s)) down to
   μ((s−1), (s)) = −1 and μ((s), (s)) = 1.
5. **ℓ(w) = 1, w = (s), s < k.** μ_𝒩(ν, w) = f(s − |ν|), with s − |ν| < m.
6. **Recursion.** There are at most (k+1)³ targets w with ≤ 3 parts and |w| ≤ k. So
   |f(m)| ≤ 2 Σ_{m′<m} |f(m′)| + E(m), with E(m) = 2(k+1)³ x² C^m + (k+1).
7. **Solving.** Put S(m) = Σ_{m′≤m} |f(m′)|. Then S(m) ≤ 3 S(m−1) + E(m), so
   S(m) ≤ Σ_{j ≤ m} 3^{m−j} E(j) ≤ (m+1) E(m) max(1, (3/C)^m).
   Since C > 3 this gives |f(m)| ≤ (m+1) E(m). ∎
Remark: the proof uses that every merge-layer target of a two-part core is a single bin. For ℓ(ν) ≥ 3 the merge
layer contains multi-bin targets, which are not top values.

## 12. Theorem: for every fixed number of parts, the growth in the number of ones is at most C(x)

**Theorem 12.1.** For every ℓ ≥ 1 there are constants D_ℓ and a polynomial P_ℓ such that for every ν ∈ 𝒩 with
ℓ(ν) = ℓ and every k ≥ |ν|,

    |μ_𝒩(ν, (k))| ≤ D_ℓ · P_ℓ(k) · C(x)^{k − |ν|},   C(1.55) ≈ 5.22,

i.e. |μ(ν ∪ 1^m, (|ν|+m))| ≤ D_ℓ P_ℓ(k) 5.22^m. The base 5.22 is absolute; only D_ℓ and P_ℓ depend on ℓ.

Proof. Induction on ℓ.
- **ℓ = 1:** μ_𝒩((p), (k)) = (−1)^{k−p} (§11, step 4). So D_1 = 1 and P_1 = 1.
- **ℓ ≥ 2:** apply Lemma 9.1 to ν.
  1. *Merged survivors have fewer parts.* A merged survivor z of a nonterminal y has no pure-ones part of size
     ≥ 2 (otherwise z ≥* y ⊔ (2); Lemma 1, step 2), so ℓ(z) ≤ ℓ(y). Since it merges two y-parts, ℓ(z) < ℓ(y) = ℓ.
     Each block of z is a set of y-parts plus at most one 1 (a slack of 2 would host the extra 2). So the number
     of merged survivors is at most N_ℓ := Bell(ℓ) · 2^ℓ.
  2. *Bound on M.* Every z has |z| ≥ |y|. By induction,
     |M(y)| ≤ N_ℓ · D_{ℓ−1} · P_{ℓ−1}(k) · C^{k − |y|}. For ℓ(z) < ℓ − 1 use D_{ℓ′} ≤ D_{ℓ−1}, after enlarging the
     constants to be monotone.
  3. *Terminal states* (with Lemma 9.2(b), which costs an extra 2^ℓ). Terminal z have ℓ(z) = ℓ and k − |z| ≤ 1. Then [z ∪ 1^{k−|z|}, (k)] has at most ℓ + 1
     atoms at each rank, and length ≤ ℓ. By Philip Hall, |μ| ≤ #chains ≤ 2^ℓ · #maximal chains
     ≤ 2^ℓ ((ℓ+1)!)² =: T_ℓ (every chain is a subchain of a maximal one, and a maximal chain is a sequence of at
     most ℓ pairwise merges).
  4. *Assembly.* Lemma 9.2 gives |W(ν, y)| ≤ x^ℓ C^{|y|−|ν|}, and the sizes telescope:
     |W(ν, y)| · C^{k−|y|} ≤ x^ℓ C^{k−|ν|}. The number of y ∈ 𝒩 with ℓ parts and |y| ≤ k is ≤ (k+1)^ℓ.
- Hence

      |μ_𝒩(ν, (k))| ≤ (k+1)^ℓ x^ℓ (N_ℓ D_{ℓ−1} P_{ℓ−1}(k) + 2^ℓ T_ℓ) C^{k−|ν|},

  which is the claim with D_ℓ = x^ℓ (N_ℓ D_{ℓ−1} + 2^ℓ T_ℓ) and P_ℓ(k) = (k+1)^ℓ (P_{ℓ−1}(k) + 1). ∎

**What remains for R1.H1.** D_ℓ ≤ Π_{j≤ℓ} x^j(N_j + T_j) grows superexponentially in ℓ, and ℓ(ν) can be as large
as k/2. So R1.H1 is now isolated as a question purely about the ℓ-dependence of the constant: cancellation inside
M(y) between merged survivors. Theorem 11.1 is the case ℓ = 2 with the sharper polynomial.
