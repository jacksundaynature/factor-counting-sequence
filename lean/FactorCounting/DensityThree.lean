import FactorCounting.Basic

/-!
# D3′: the value 3 has density zero, unconditionally (notes/05 §12.1, MathOverflow 376929 question (3))

**Theorem** `occ_three_le`: for every `N`, `occ N 3 ≤ π(N) + √N + 1` (`Nat.primeCounting`, `Nat.sqrt`);
`occ_three_le'`: the same with `π(N+1)`.

Steps:
* `three_pred`: if `F t = 3`, then `t ≥ 3` and `x = F (t-1)` is a first occurrence none of whose
  divisors `> 1`, other than `x` itself, occurred before `t - 1`;
* `succ_three`: the `m`-th `3` (`m = occ t 3`) is followed by `m + 2`;
* `occ_hit`: the `y`-th occurrence of `d` exists if `y ≤ occ N d`;
* `small_seen`: if `m = occ t 3 ≥ 3`, every `w ∈ [2, m]` occurs before `t - 1`;
* `three_pred_rough`: hence every prime factor of `x` exceeds `m`, and `x` is prime or `(m+1)^2 ≤ x`;
* counting: times whose predecessor is prime inject into the primes `≤ N`; the others have rank `≤ 2`
  or `m + 1 ≤ √N`.
-/

namespace FactorCounting

open Finset

lemma occ_zero_le (d : ℕ) : occ 0 d ≤ 1 := by
  unfold occ
  calc ((range (0 + 1)).filter (fun j => F j = d)).card ≤ (range (0 + 1)).card := card_filter_le _ _
    _ = 1 := by simp

lemma occ_mono' {a b : ℕ} (d : ℕ) (hab : a ≤ b) : occ a d ≤ occ b d := by
  rw [occ_split d hab]; omega

lemma occ_pos_of {t d : ℕ} (h : F t = d) : 1 ≤ occ t d := by
  unfold occ
  exact card_pos.mpr ⟨t, by simp [h]⟩

/-- The `y`-th occurrence of `d` exists (`1 ≤ y ≤ occ N d`). -/
theorem occ_hit {d N y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ occ N d) :
    ∃ s, s ≤ N ∧ F s = d ∧ occ s d = y := by
  classical
  have ex : ∃ s, y ≤ occ s d := ⟨N, hy2⟩
  set s := Nat.find ex
  have hs : y ≤ occ s d := Nat.find_spec ex
  have hsN : s ≤ N := Nat.find_min' ex hy2
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · -- s = 0
    rw [h0] at hs hsN
    have h1 := occ_zero_le d
    have hy : y = 1 := by omega
    have hocc : occ 0 d = 1 := by omega
    refine ⟨0, by omega, ?_, by rw [hocc, hy]⟩
    by_contra hne
    unfold occ at hocc
    rw [show (range (0 + 1)).filter (fun j => F j = d) = ∅ by
      ext j; simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hj; have : j = 0 := by omega
      subst this; exact hne] at hocc
    simp at hocc
  · obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hprev : occ s' d < y := by
      have := Nat.find_min ex (show s' < s by omega)
      omega
    have hstep := occ_succ s' d
    rw [← hs'] at hstep
    by_cases hF : F s = d
    · rw [if_pos hF] at hstep
      exact ⟨s, hsN, hF, by omega⟩
    · rw [if_neg hF] at hstep
      omega

lemma F_eq_three_ge {t : ℕ} (h : F t = 3) : 3 ≤ t := by
  by_contra hlt
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · simp [F_zero] at h
  · simp [F_one] at h
  · simp [F_two] at h

/-- The `m`-th `3` is followed by `m + 2`. -/
theorem succ_three {t : ℕ} (h : F t = 3) : F (t + 1) = occ t 3 + 2 := by
  have ht := F_eq_three_ge h
  rw [F_succ_two_add (by omega), h]
  rw [show (Nat.divisors 3).erase 1 = {3} by decide]
  simp; omega

/-- The predecessor of a `3` is a first occurrence with no earlier divisor `> 1`. -/
theorem three_pred {n : ℕ} (h : F (n + 1) = 3) :
    2 ≤ n ∧ (∀ j < n, F j ≠ F n) ∧ (∀ j < n, F j ∣ F n → F j = 1) := by
  have hn : 2 ≤ n := by have := F_eq_three_ge h; omega
  have hsum := F_succ_two_add (n := n) (by omega)
  rw [h] at hsum
  set x := F n
  have hx1 : x ≠ 1 := F_ne_one hn
  have hxmem : x ∈ x.divisors.erase 1 :=
    mem_erase.mpr ⟨hx1, Nat.mem_divisors_self _ (F_pos n).ne'⟩
  have hsum1 : ∑ d ∈ x.divisors.erase 1, occ n d = 1 := by omega
  have hxpos : 1 ≤ occ n x := occ_pos_of rfl
  have hsplit := add_sum_erase (x.divisors.erase 1) (fun d => occ n d) hxmem
  have hx_eq : occ n x = 1 := by omega
  have hrest : ∑ d ∈ (x.divisors.erase 1).erase x, occ n d = 0 := by omega
  rw [sum_eq_zero_iff] at hrest
  -- first occurrence
  have hfirst : ∀ j < n, F j ≠ x := by
    intro j hj hFj
    have : ({j, n} : Finset ℕ) ⊆ (range (n + 1)).filter (fun i => F i = x) := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp only [mem_filter, mem_range]; exact ⟨by omega, hFj⟩
      · simp only [mem_filter, mem_range]; exact ⟨by omega, rfl⟩
    have hc := card_le_card this
    rw [card_insert_of_notMem (by simp; omega), card_singleton] at hc
    unfold occ at hx_eq; omega
  refine ⟨hn, hfirst, ?_⟩
  intro j hj hd
  by_contra hne
  have hmem : F j ∈ (x.divisors.erase 1).erase x :=
    mem_erase.mpr ⟨hfirst j hj, mem_erase.mpr ⟨hne, Nat.mem_divisors.mpr ⟨hd, (F_pos n).ne'⟩⟩⟩
  have h0 := hrest _ hmem
  have := occ_pos_of (t := j) (d := F j) rfl
  have := occ_mono' (F j) (show j ≤ n by omega)
  omega

/-- If `m = occ t 3 ≥ 3` (with `F t = 3`), every `w ∈ [2, m]` occurs before `t - 1`. -/
theorem small_seen {t : ℕ} (h : F t = 3) (hm : 3 ≤ occ t 3) :
    ∀ w, 2 ≤ w → w ≤ occ t 3 → ∃ j, j + 1 < t ∧ F j = w := by
  have ht := F_eq_three_ge h
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  obtain ⟨-, hfirst, -⟩ := three_pred h
  -- the (m-1)-th 3, at time s2
  obtain ⟨s2, hs2t, hFs2, hocc2⟩ := occ_hit (d := 3) (N := n + 1) (y := occ (n + 1) 3 - 1)
    (by omega) (by omega)
  have hs2lt : s2 < n + 1 := by
    by_contra hge
    have : s2 = n + 1 := by omega
    rw [this] at hocc2; omega
  have hs2ne : s2 ≠ n := by
    intro heq
    -- then F n = 3 is not a first occurrence: the first 3 is at time 3 < n
    have h3 : F 3 = 3 := F_three
    have hn3 : 3 < n := by
      by_contra hle
      have : n = 3 := by have := F_eq_three_ge h; have := F_eq_three_ge hFs2; omega
      subst this
      -- occ 4 3 = 2 (times 3, 4) but m ≥ 3
      have : occ (3 + 1) 3 ≤ 2 := by
        unfold occ
        calc ((range (3 + 1 + 1)).filter (fun j => F j = 3)).card ≤ ({3, 4} : Finset ℕ).card := by
              apply card_le_card; intro j hj
              simp only [mem_filter, mem_range] at hj
              simp only [mem_insert, mem_singleton]
              rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with h' | h' | h' | h' | h'
              · subst h'; simp [F_zero] at hj
              · subst h'; simp [F_one] at hj
              · subst h'; simp [F_two] at hj
              · left; exact h'
              · right; exact h'
          _ ≤ 2 := card_le_two
      omega
    exact hfirst 3 hn3 (by rw [h3, ← heq, hFs2])
  have hs2n : s2 + 1 < n + 1 := by omega
  have hs2ge := F_eq_three_ge hFs2
  intro w hw2 hwm
  rcases (show w = 2 ∨ 3 ≤ w by omega) with rfl | hw3
  · exact ⟨2, by omega, F_two⟩
  · -- the (w-2)-th 3, at time s
    obtain ⟨s, hst, hFs, hocc⟩ := occ_hit (d := 3) (N := n + 1) (y := w - 2) (by omega) (by omega)
    have hss2 : s < s2 := by
      by_contra hge
      have := occ_mono' 3 (show s2 ≤ s by omega)
      omega
    refine ⟨s + 1, by omega, ?_⟩
    rw [succ_three hFs, hocc]; omega

/-- The predecessor `x` of the `m`-th `3` (`m ≥ 3`) is prime or `(m+1)^2 ≤ x`. -/
theorem three_pred_rough {n : ℕ} (h : F (n + 1) = 3) (hm : 3 ≤ occ (n + 1) 3) :
    (F n).Prime ∨ (occ (n + 1) 3 + 1) ^ 2 ≤ F n := by
  obtain ⟨hn, hfirst, hprim⟩ := three_pred h
  set m := occ (n + 1) 3
  set x := F n
  have hseen := small_seen h hm
  have hx2 : 2 ≤ x := two_le_F hn
  -- every prime factor of x exceeds m
  have hrough : m < x.minFac := by
    by_contra hle
    push Not at hle
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    obtain ⟨j, hj, hFj⟩ := hseen x.minFac hp.two_le hle
    have := hprim j (by omega) (by rw [hFj]; exact Nat.minFac_dvd x)
    rw [hFj] at this; exact hp.one_lt.ne' this
  by_cases hxp : x.Prime
  · exact Or.inl hxp
  · right
    have hsq := Nat.minFac_sq_le_self (by omega) hxp
    calc (m + 1) ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left hrough 2
      _ ≤ x := hsq

open scoped Nat.Prime in
/-- **D3′.** `occ N 3 ≤ π(N) + √N + 1` for every `N`. -/
theorem occ_three_le (N : ℕ) : occ N 3 ≤ Nat.primeCounting N + Nat.sqrt N + 1 := by
  classical
  set T := (range (N + 1)).filter (fun t => F t = 3)
  have hT : occ N 3 = T.card := rfl
  set A := T.filter (fun t => (F (t - 1)).Prime)
  set B := T.filter (fun t => ¬ (F (t - 1)).Prime)
  have hAB : T.card = A.card + B.card := (card_filter_add_card_filter_not _).symm
  -- A injects into the primes ≤ N
  have hA : A.card ≤ Nat.primeCounting N := by
    have hmaps : ∀ t ∈ A, F (t - 1) ∈ (range (N + 1)).filter Nat.Prime := by
      intro t ht
      simp only [A, T, mem_filter, mem_range] at ht
      simp only [mem_filter, mem_range]
      refine ⟨?_, ht.2⟩
      have := F_le (t - 1); have := F_eq_three_ge ht.1.2; omega
    have hinj : Set.InjOn (fun t => F (t - 1)) A := by
      intro t ht t' ht' heq
      simp only [A, T, coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at ht ht'
      have h1 := F_eq_three_ge ht.1.2
      have h2 := F_eq_three_ge ht'.1.2
      obtain ⟨-, hf1, -⟩ := three_pred (n := t - 1) (by rw [show t - 1 + 1 = t by omega]; exact ht.1.2)
      obtain ⟨-, hf2, -⟩ := three_pred (n := t' - 1) (by rw [show t' - 1 + 1 = t' by omega]; exact ht'.1.2)
      simp only at heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hf2 (t - 1) (by omega) heq
      · exact hf1 (t' - 1) (by omega) heq.symm
    have := card_le_card_of_injOn _ hmaps hinj
    rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow]
    exact this
  -- B: rank ≤ 2 or rank + 1 ≤ √N; ranks are injective
  have hB : B.card ≤ Nat.sqrt N + 1 := by
    have hmaps : ∀ t ∈ B, occ t 3 ∈ Icc 1 (Nat.sqrt N + 1) := by
      intro t ht
      simp only [B, T, mem_filter, mem_range] at ht
      have h1 := F_eq_three_ge ht.1.2
      have hpos := occ_pos_of ht.1.2
      simp only [mem_Icc]
      refine ⟨hpos, ?_⟩
      by_cases hm : 3 ≤ occ t 3
      · have hr := three_pred_rough (n := t - 1) (by rw [show t - 1 + 1 = t by omega]; exact ht.1.2)
          (by rw [show t - 1 + 1 = t by omega]; exact hm)
        rw [show t - 1 + 1 = t by omega] at hr
        rcases hr with hp | hsq
        · exact absurd hp ht.2
        · have hx := F_le (t - 1)
          have hxN : F (t - 1) ≤ N := by omega
          have : (occ t 3 + 1) * (occ t 3 + 1) ≤ N :=
            calc (occ t 3 + 1) * (occ t 3 + 1) = (occ t 3 + 1) ^ 2 := (sq _).symm
              _ ≤ F (t - 1) := hsq
              _ ≤ N := hxN
          have := Nat.le_sqrt.mpr this
          omega
      · have : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
        omega
    have hinj : Set.InjOn (fun t => occ t 3) B := by
      intro t ht t' ht' heq
      simp only [B, T, coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at ht ht'
      simp only at heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := succ_lt_succ hlt ht.1.2 ht'.1.2
        rw [succ_three ht.1.2, succ_three ht'.1.2] at this; omega
      · have := succ_lt_succ hlt ht'.1.2 ht.1.2
        rw [succ_three ht.1.2, succ_three ht'.1.2] at this; omega
    have := card_le_card_of_injOn _ hmaps hinj
    simpa using this
  omega

/-- **D3′** with `π(N+1)`. -/
theorem occ_three_le' (N : ℕ) : occ N 3 ≤ Nat.primeCounting (N + 1) + Nat.sqrt N + 1 :=
  (occ_three_le N).trans (by
    have := Nat.monotone_primeCounting (show N ≤ N + 1 by omega); omega)

end FactorCounting
