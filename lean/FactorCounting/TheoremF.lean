import FactorCounting.WindowCounter
import FactorCounting.WeightedSum
import FactorCounting.SmallMass

/-!
# Theorem F, exact finite form (notes/04 §28 L8)

Window `(T, N]`, `1 ≤ T ≤ N`; `Φ y := Ω y < K`; `X` = #{n ∈ (T, N] : Ω(F n) < K}.
`Hs = ∑_{t ∈ [2, N+1]} 1/t`, `Sb = 2 (E · Hs + 2 (X + 1))`.

`theoremF_core`: under
* the density hypothesis `WindowDensity Φ N E η` with `0 ≤ η ≤ 1/2` and `η/(1−η) · Hs ≤ 1/2`,
* the Theorem E hypotheses (`τ(F n) ≤ τm` for `n ≤ N`, `τm · Hh ≤ V`, `1 ≤ D`, `hbig`),
* `V ≤ N + 1`, `D ≤ N + 2`,
* (H4) `4 ((T + 1) + V · Sb) < N`, (H5) `(T + 1) + D · Sb ≤ Hh`,
we get `False`. In the final file `X < N^{1/10}` is shown to imply (H4), (H5), so `X ≥ N^{1/10}`.
-/

namespace FactorCounting

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

theorem theoremF_core {N T K E V Hh D τm : ℕ} {η : ℝ}
    (hT : 1 ≤ T) (hTN : T ≤ N)
    (hdens : WindowDensity (fun y => Ω y < K) N E η) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hκ : η / (1 - η) * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t ≤ 1 / 2)
    (hτ : ∀ n ≤ N, (F n).divisors.card ≤ τm) (hV : τm * Hh ≤ V) (hD : 1 ≤ D)
    (hbig : 2 * (((N + 1) / (Hh + 1)) * ((N + 1) / D + 1)) ^ 2 + 2 ≤ N)
    (hVN : V ≤ N + 1) (hDN : D ≤ N + 2)
    (hH4 : 4 * ((T : ℝ) + 1 + V * (2 * (E * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t +
      2 * ((((Ico (T + 1) (N + 1)).filter (fun n => Ω (F n) < K)).card : ℝ) + 1)))) < N)
    (hH5 : (T : ℝ) + 1 + D * (2 * (E * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t +
      2 * ((((Ico (T + 1) (N + 1)).filter (fun n => Ω (F n) < K)).card : ℝ) + 1))) ≤ Hh) :
    False := by
  classical
  set Φ : ℕ → Prop := fun y => Ω y < K
  set W := N + 1
  set Hs := ∑ t ∈ Icc 2 W, (1 : ℝ) / t
  set X := ((Ico (T + 1) (N + 1)).filter (fun n => Ω (F n) < K)).card
  set κ := η / (1 - η)
  have h1η : (0 : ℝ) < 1 - η := by linarith
  have hκ0 : 0 ≤ κ := div_nonneg hη0 h1η.le
  set h : ℕ → ℝ := fun v => (winH T N v : ℝ)
  set a : ℕ → ℝ := fun v => (E : ℝ) + 2 * (winX Φ T N v : ℝ)
  -- recursion for v ∈ [2, W]
  have hrec : ∀ v ∈ Icc 2 W, h v ≤ κ * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e + a v := by
    intro v hv
    rw [mem_Icc] at hv
    have hwd := window_density Φ hT hTN hv.1 hη0 hη hdens (v := v)
    have hP : (winP T N v : ℝ) = ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e := by
      rw [winP_eq_sum (by omega)]
      push_cast
      apply sum_congr
      · ext e
        simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        constructor
        · rintro ⟨⟨hd, _⟩, h1, h2⟩
          exact ⟨⟨by omega, by omega⟩, hd, by omega⟩
        · rintro ⟨⟨h1, h2⟩, hd, hne⟩
          have := Nat.le_of_dvd (by omega) hd
          exact ⟨⟨hd, by omega⟩, by omega, lt_of_le_of_ne this hne⟩
      · intro e _; rfl
    simp only [h, a]
    rw [← hP]
    linarith
  have hS := weighted_sum hκ0 hκ h a (fun v => by positivity) hrec
  set S := ∑ v ∈ Icc 2 W, h v / v
  -- bound the a-sum
  have hX : ∑ v ∈ Icc 2 W, (winX Φ T N v : ℝ) ≤ X + 1 := by
    have h1 := sum_winX_le Φ (T := T) (N := N) (Icc 2 W)
    have h2 : ((Ico (T + 1) (N + 1)).filter (fun t => Φ (F (t + 1)))).card ≤ X + 1 := by
      have hsub : (Ico (T + 1) (N + 1)).filter (fun t => Φ (F (t + 1))) ⊆
          insert N (((Ico (T + 1) (N + 1)).filter (fun n => Ω (F n) < K)).image (fun n => n - 1)) := by
        intro t ht
        simp only [mem_filter, mem_Ico] at ht
        rw [mem_insert, mem_image]
        by_cases htN : t = N
        · exact Or.inl htN
        · right
          refine ⟨t + 1, ?_, by omega⟩
          simp only [mem_filter, mem_Ico]
          exact ⟨⟨by omega, by omega⟩, ht.2⟩
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by
        have := card_image_le (s := (Ico (T + 1) (N + 1)).filter (fun n => Ω (F n) < K))
          (f := fun n => n - 1)
        omega))
    have : (∑ v ∈ Icc 2 W, winX Φ T N v : ℕ) ≤ X + 1 := h1.trans h2
    exact_mod_cast this
  have hA : ∑ v ∈ Icc 2 W, a v / v ≤ E * Hs + 2 * (X + 1) := by
    calc ∑ v ∈ Icc 2 W, a v / v
        = (E : ℝ) * Hs + 2 * ∑ v ∈ Icc 2 W, (winX Φ T N v : ℝ) / v := by
          simp only [a, Hs]
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl; intro v _; ring
      _ ≤ E * Hs + 2 * ∑ v ∈ Icc 2 W, (winX Φ T N v : ℝ) := by
          gcongr with v hv
          have hv1 : (1 : ℝ) ≤ v := by
            have := (mem_Icc.mp hv).1; exact_mod_cast (by omega : 1 ≤ v)
          exact div_le_self (by positivity) hv1
      _ ≤ E * Hs + 2 * (X + 1) := by linarith
  set Sb : ℝ := 2 * (E * Hs + 2 * (X + 1))
  have hSb : S ≤ Sb := by
    have := hS; simp only [Sb]; linarith
  have hS0 : 0 ≤ S := sum_nonneg fun v _ => by positivity
  -- each window count is ≤ v · S
  have hhv : ∀ v ∈ Icc 2 W, (winH T N v : ℝ) ≤ v * Sb := by
    intro v hv
    have hvpos : (0 : ℝ) < v := by have := (mem_Icc.mp hv).1; exact_mod_cast (by omega : 0 < v)
    have : (winH T N v : ℝ) / v ≤ S :=
      single_le_sum (f := fun v => h v / v) (fun w _ => by positivity) hv
    rw [div_le_iff₀ hvpos] at this
    nlinarith
  -- Theorem E
  rcases smallMass hτ hV hD hbig with hI | ⟨d, hdD, hocc⟩
  · -- (I) contradicts (H4)
    have hcount : ((range (N + 1)).filter (fun n => F n ≤ V)).card ≤
        (T + 1) + ∑ v ∈ Icc 2 V, winH T N v := by
      have hsub : (range (N + 1)).filter (fun n => F n ≤ V) ⊆
          range (T + 1) ∪ (Icc 2 V).biUnion (fun v => (Ico (T + 1) (N + 1)).filter (fun t => F t = v)) := by
        intro n hn
        simp only [mem_filter, mem_range] at hn
        rw [mem_union, mem_range, mem_biUnion]
        by_cases hnT : n < T + 1
        · exact Or.inl hnT
        · right
          refine ⟨F n, mem_Icc.mpr ⟨two_le_F (by omega), hn.2⟩, ?_⟩
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      rw [card_range]
      exact Nat.add_le_add_left card_biUnion_le _
    have hsumV : (∑ v ∈ Icc 2 V, (winH T N v : ℝ)) ≤ V * S := by
      calc (∑ v ∈ Icc 2 V, (winH T N v : ℝ)) ≤ ∑ v ∈ Icc 2 V, (V : ℝ) * (h v / v) := by
            apply sum_le_sum; intro v hv
            have hvpos : (0 : ℝ) < v := by
              have := (mem_Icc.mp hv).1; exact_mod_cast (by omega : 0 < v)
            have hvV : (v : ℝ) ≤ V := by exact_mod_cast (mem_Icc.mp hv).2
            simp only [h]
            rw [mul_div_assoc', le_div_iff₀ hvpos]
            have : (0 : ℝ) ≤ winH T N v := by positivity
            nlinarith
        _ = V * ∑ v ∈ Icc 2 V, h v / v := by rw [mul_sum]
        _ ≤ V * S := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply sum_le_sum_of_subset_of_nonneg
            · intro v hv; rw [mem_Icc] at hv ⊢; omega
            · intro v _ _; positivity
    have hcR : (((range (N + 1)).filter (fun n => F n ≤ V)).card : ℝ) ≤ (T + 1) + V * S := by
      have := (Nat.cast_le (α := ℝ)).mpr hcount
      push_cast at this
      linarith
    have hIR : (N : ℝ) ≤ 4 * (((range (N + 1)).filter (fun n => F n ≤ V)).card : ℝ) := by
      exact_mod_cast hI
    have : (V : ℝ) * S ≤ V * Sb := mul_le_mul_of_nonneg_left hSb (by positivity)
    linarith
  · -- (II) contradicts (H5)
    have hsplit := occ_eq_add_winH d hTN
    have hoccT : occ T d ≤ T + 1 := by
      unfold occ; exact (card_filter_le _ _).trans (by simp)
    rcases (show d < 2 ∨ 2 ≤ d by omega) with hd2 | hd2
    · -- d = 0 or 1: occ N d ≤ 2 ≤ T + 1
      have : occ N d ≤ 2 := by
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
        · unfold occ
          have : (range (N + 1)).filter (fun j => F j = 0) = ∅ := by
            rw [filter_eq_empty_iff]; intro j _ hj; have := F_pos j; omega
          rw [this]; simp
        · rw [occ_one (by omega)]
      have hSb0 : 0 ≤ Sb := le_trans hS0 hSb
      have : (Hh : ℝ) < 2 := by exact_mod_cast (show Hh < 2 by omega)
      have : (0 : ℝ) ≤ D * Sb := by positivity
      have : (2 : ℝ) ≤ T + 1 := by exact_mod_cast (show 2 ≤ T + 1 by omega)
      linarith
    · have hdW : d ∈ Icc 2 W := mem_Icc.mpr ⟨hd2, by omega⟩
      have hh := hhv d hdW
      have hdD' : (d : ℝ) ≤ D := by exact_mod_cast hdD.le
      have hSb0 : 0 ≤ Sb := le_trans hS0 hSb
      have : (d : ℝ) * Sb ≤ D * Sb := mul_le_mul_of_nonneg_right hdD' hSb0
      have hoccR : (occ N d : ℝ) ≤ (T + 1) + d * Sb := by
        have := (Nat.cast_le (α := ℝ)).mpr hoccT
        rw [hsplit]; push_cast at this ⊢; linarith
      have : (Hh : ℝ) < occ N d := by exact_mod_cast hocc
      linarith

end FactorCounting
