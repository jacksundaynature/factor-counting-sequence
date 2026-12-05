import FactorCounting.Tree.Basic

/-!
# Theorem T (notes/05 §11): in the tree world no value occurs infinitely often

Proof:
* let `v*` be the least recurring value; its proper ancestors are smaller, hence occur finitely often,
  so after some `T0` only `v*` itself among its ancestors occurs (`freeze`);
* a visit `s > T0` to `v*` outputs `K' + #visits in (T0, s]`, so the successors of the visits before
  `t - 1` fill `(K', K' + |V(t)|]` (`fill`);
* if `z ≥ A·2^{v*}` (`A = K' + 1`), then `z` has `v* + 1` distinct ancestors in `[A, A·2^{v*+1})`
  (`many_anc`); once `|V(t)| ≥ A·2^{v*+1}` they have all occurred, so the predecessor `z` of the visit
  `t` (with `cnt(z) = v*`) satisfies `z < A·2^{v*}`;
* pair injectivity bounds those visits by `A·2^{v*}`; the others lie in `V` of the last one plus two.
-/

namespace FactorCounting.Tree

open Finset

/-- Some ancestor of `z` lies in `[A·2^r, A·2^{r+1})` when `A·2^r ≤ z`. -/
lemma anc_window {A r : ℕ} (hA : 1 ≤ A) : ∀ z, A * 2 ^ r ≤ z →
    ∃ w, anc w z ∧ A * 2 ^ r ≤ w ∧ w < A * 2 ^ (r + 1) := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
  intro hz
  by_cases hlt : z < A * 2 ^ (r + 1)
  · exact ⟨z, anc_self z, hz, hlt⟩
  · have h2 : A * 2 ^ r ≤ z / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      rw [pow_succ] at hlt; nlinarith
    have hpos : 0 < A * 2 ^ r := Nat.mul_pos hA (Nat.two_pow_pos r)
    obtain ⟨w, hw, h1, h2'⟩ := ih (z / 2) (Nat.div_lt_self (by omega) (by norm_num)) h2
    exact ⟨w, anc_of_anc_half hw, h1, h2'⟩

/-- If every value in `[A, A·2^{r+1})` has occurred by time `n` and `A·2^r ≤ z`, then `cnt n z ≥ r + 1`. -/
lemma many_anc {A r n z : ℕ} (hA : 1 ≤ A) (hz : A * 2 ^ r ≤ z)
    (hocc : ∀ y, A ≤ y → y < A * 2 ^ (r + 1) → ∃ j ≤ n, T j = y) : r + 1 ≤ cnt n z := by
  classical
  obtain ⟨w, hw, hw1, hw2⟩ := anc_window hA z hz
  -- the values w / 2^e, e ≤ r
  have hlow : ∀ e ≤ r, A ≤ w / 2 ^ e := by
    intro e he
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos e)]
    calc A * 2 ^ e ≤ A * 2 ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) he)
      _ ≤ w := hw1
  have hup : ∀ e, w / 2 ^ e < A * 2 ^ (r + 1) := fun e => lt_of_le_of_lt (Nat.div_le_self _ _) hw2
  have hanc : ∀ e, anc (w / 2 ^ e) z := by
    intro e
    obtain ⟨j, hj⟩ := anc_iff.mp hw
    exact anc_iff.mpr ⟨j + e, by rw [hj, Nat.div_div_eq_div_mul, ← pow_add]⟩
  choose! tm htm1 htm2 using fun e (he : e ∈ range (r + 1)) =>
    hocc (w / 2 ^ e) (hlow e (by simp at he; omega)) (hup e)
  have hmaps : ∀ e ∈ range (r + 1), tm e ∈ (range (n + 1)).filter (fun j => anc (T j) z) := by
    intro e he
    simp only [mem_filter, mem_range]
    exact ⟨by have := htm1 e he; omega, by rw [htm2 e he]; exact hanc e⟩
  have key : ∀ e e', e < e' → e' ≤ r → w / 2 ^ e' < w / 2 ^ e := by
    intro e e' hlt hr
    have hA1 := hlow e (by omega)
    have hstep : w / 2 ^ e' ≤ w / 2 ^ e / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
    have : w / 2 ^ e / 2 < w / 2 ^ e := Nat.div_lt_self (by omega) (by norm_num)
    omega
  have hinj : Set.InjOn tm (range (r + 1)) := by
    intro e he e' he' heq
    have hv : w / 2 ^ e = w / 2 ^ e' := by rw [← htm2 e he, ← htm2 e' he', heq]
    simp only [coe_range, Set.mem_Iio] at he he'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := key e e' h (by omega); omega
    · have := key e' e h (by omega); omega
  have := card_le_card_of_injOn tm hmaps hinj
  rw [card_range] at this
  exact this

/-- If `v` occurs infinitely often, its occurrences in `[a, N+1)` are unbounded in `N`. -/
lemma many_visits {v a : ℕ} (hv : ∀ N, ∃ n > N, T n = v) (m : ℕ) :
    ∃ N, m ≤ ((Ico a (N + 1)).filter (fun j => T j = v)).card := by
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hn, hTn⟩ := hv (max N a)
    refine ⟨n, ?_⟩
    have hsub : insert n ((Ico a (N + 1)).filter (fun j => T j = v)) ⊆
        (Ico a (n + 1)).filter (fun j => T j = v) := by
      intro j hj
      simp only [mem_insert, mem_filter, mem_Ico] at hj ⊢
      rcases hj with rfl | hj
      · exact ⟨⟨by omega, by omega⟩, hTn⟩
      · exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp; omega)] at this
    omega

/-- **Theorem T.** No value occurs infinitely often. -/
theorem no_recurrence (v : ℕ) : ∃ N, ∀ n > N, T n ≠ v := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∃ v, ∀ N, ∃ n > N, T n = v := ⟨v, hcon⟩
  set vs := Nat.find hex
  have hvs : ∀ N, ∃ n > N, T n = vs := Nat.find_spec hex
  have hmin : ∀ w < vs, ∃ N, ∀ n > N, T n ≠ w := by
    intro w hw
    have := Nat.find_min hex hw
    push Not at this
    exact this
  choose! Nw hNw using hmin
  set T0 := (range vs).sup Nw
  have hafter : ∀ n > T0, ∀ w < vs, T n ≠ w := by
    intro n hn w hw
    exact hNw w hw n (lt_of_le_of_lt (le_sup (f := Nw) (mem_range.mpr hw)) hn)
  -- freeze: for j > T0, anc (T j) vs ↔ T j = vs
  have hanc_eq : ∀ j > T0, anc (T j) vs → T j = vs := by
    intro j hj ha
    have hle := anc_le ha
    by_contra hne
    exact hafter j hj (T j) (by omega) rfl
  set K' := cnt T0 vs
  set vis : ℕ → ℕ → Finset ℕ := fun a b => (Ico a b).filter (fun j => T j = vs)
  have hfreeze : ∀ s > T0, T s = vs → T (s + 1) = K' + (vis (T0 + 1) (s + 1)).card := by
    intro s hs hTs
    rw [T_succ, hTs, cnt_split vs hs.le]
    congr 1
    apply congrArg card
    ext j
    simp only [mem_filter, mem_Ico, vis]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hanc_eq j (by omega) h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ anc_self _⟩
  -- fill: successors of the visits before t - 1 cover (K', K' + |V(t)|]
  have hfill : ∀ t, ∀ y, K' < y → y ≤ K' + (vis (T0 + 1) (t - 1)).card → ∃ j ≤ t - 1, T j = y := by
    intro t y hy1 hy2
    set V := vis (T0 + 1) (t - 1)
    have hmaps : ∀ s ∈ V, T (s + 1) ∈ Ioc K' (K' + V.card) := by
      intro s hs
      simp only [V, vis, mem_filter, mem_Ico] at hs
      rw [hfreeze s (by omega) hs.2, mem_Ioc]
      constructor
      · have : s ∈ vis (T0 + 1) (s + 1) := by simp [vis, mem_filter, mem_Ico]; omega
        have := card_pos.mpr ⟨s, this⟩; omega
      · have : vis (T0 + 1) (s + 1) ⊆ V := by
          intro j hj; simp only [V, vis, mem_filter, mem_Ico] at hj ⊢; exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
        have := card_le_card this; omega
    have hinj : Set.InjOn (fun s => T (s + 1)) V := by
      intro s hs s' hs' heq
      simp only [V, vis, coe_filter, mem_Ico, Set.mem_ofPred_eq] at hs hs'
      simp only at heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := T_succ_lt h (hs.2.trans hs'.2.symm); omega
      · have := T_succ_lt h (hs'.2.trans hs.2.symm); omega
    have himg : V.image (fun s => T (s + 1)) = Ioc K' (K' + V.card) := by
      apply eq_of_subset_of_card_le
      · intro y hy; rw [mem_image] at hy; obtain ⟨s, hs, rfl⟩ := hy; exact hmaps s hs
      · rw [card_image_of_injOn hinj, Nat.card_Ioc]; omega
    have hyI : y ∈ Ioc K' (K' + V.card) := mem_Ioc.mpr ⟨hy1, hy2⟩
    rw [← himg, mem_image] at hyI
    obtain ⟨s, hs, hsy⟩ := hyI
    simp only [V, vis, mem_filter, mem_Ico] at hs
    exact ⟨s + 1, by omega, hsy⟩
  -- the bound on predecessors of late visits
  set A := K' + 1
  set L0 := A * 2 ^ (vs + 1)
  set Z := A * 2 ^ vs
  have hpred : ∀ t, T0 + 2 ≤ t → T t = vs → L0 ≤ (vis (T0 + 1) (t - 1)).card → T (t - 1) < Z := by
    intro t ht hTt hL
    by_contra hge
    push Not at hge
    have hc := many_anc (n := t - 1) (by omega : 1 ≤ A) hge (fun y hy1 hy2 =>
      hfill t y (by omega) (by omega))
    have : T t = cnt (t - 1) (T (t - 1)) := by
      rw [show t = t - 1 + 1 by omega, T_succ]; simp
    omega
  -- counting contradiction
  obtain ⟨N, hN⟩ := many_visits hvs (a := T0 + 2) (L0 + Z + 3)
  set W := (Ico (T0 + 2) (N + 1)).filter (fun j => T j = vs)
  set Good := W.filter (fun t => L0 ≤ (vis (T0 + 1) (t - 1)).card)
  set Bad := W.filter (fun t => ¬ L0 ≤ (vis (T0 + 1) (t - 1)).card)
  have hWsplit : W.card = Good.card + Bad.card := (card_filter_add_card_filter_not _).symm
  have hGood : Good.card ≤ Z := by
    have hmaps : ∀ t ∈ Good, T (t - 1) ∈ range Z := by
      intro t ht
      simp only [Good, W, mem_filter, mem_Ico] at ht
      exact mem_range.mpr (hpred t ht.1.1.1 ht.1.2 ht.2)
    have hinj : Set.InjOn (fun t => T (t - 1)) Good := by
      intro t ht t' ht' heq
      simp only [Good, W, coe_filter, mem_filter, mem_Ico, Set.mem_ofPred_eq] at ht ht'
      simp only at heq
      have := @T_pair_injective (t - 1) (t' - 1) (by
        simp only [Prod.mk.injEq]
        refine ⟨heq, ?_⟩
        rw [show t - 1 + 1 = t by omega, show t' - 1 + 1 = t' by omega, ht.1.2, ht'.1.2])
      omega
    have := card_le_card_of_injOn _ hmaps hinj
    simpa using this
  have hBad : Bad.card ≤ L0 + 1 := by
    rcases Bad.eq_empty_or_nonempty with h | h
    · rw [h]; simp
    · set tm := Bad.max' h
      have htm : tm ∈ Bad := max'_mem Bad h
      have hsub : Bad ⊆ vis (T0 + 1) (tm - 1) ∪ {tm - 1, tm} := by
        intro t ht
        have hle : t ≤ tm := le_max' Bad t ht
        simp only [Bad, W, mem_filter, mem_Ico] at ht
        simp only [mem_union, mem_insert, mem_singleton, vis, mem_filter, mem_Ico]
        by_cases hlt : t < tm - 1
        · left; exact ⟨⟨by omega, hlt⟩, ht.1.2⟩
        · right; omega
      have h1 := card_le_card hsub
      have h2 := card_union_le (vis (T0 + 1) (tm - 1)) ({tm - 1, tm} : Finset ℕ)
      have h3 : ({tm - 1, tm} : Finset ℕ).card ≤ 2 := card_le_two
      simp only [Bad, mem_filter] at htm
      omega
  omega

/-- Consequently every value occurs only finitely often: `tocc` is eventually constant. -/
theorem finite_occurrences (v : ℕ) : ∃ M, ∀ N, tocc N v ≤ M := by
  obtain ⟨N0, hN0⟩ := no_recurrence v
  refine ⟨tocc N0 v, fun N => ?_⟩
  rcases le_or_gt N N0 with h | h
  · unfold tocc; exact card_le_card (filter_subset_filter _ (range_subset_range.mpr (by omega)))
  · rw [tocc_split v h.le]
    have : ((Ico (N0 + 1) (N + 1)).filter (fun j => T j = v)) = ∅ := by
      ext j; simp only [mem_filter, mem_Ico, Finset.notMem_empty, iff_false, not_and]
      intro hj; exact hN0 j (by omega)
    rw [this]; simp

end FactorCounting.Tree
