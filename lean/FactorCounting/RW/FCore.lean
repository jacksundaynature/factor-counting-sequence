import FactorCounting.RW.F
import FactorCounting.RW.A

/-!
# Theorem F in class form, exact finite form (notes/08b Lemma 2.8)

`cl_theoremF_core`: `False` under the class-form size conditions, with
`X = #{n ∈ (T, N] : Ω(g(c n)) < K}`, `Hs = ∑_{t ∈ [2, N+1]} 1/t`, `Sb = 2 (E Hs + 3 (X + 1))`:
(H4') `4 ((T+1) + X + V Sb) < N`, (H5') `(T+1) + D Sb ≤ Hh`, (H5'') `(T+1) + X ≤ Hh`.
-/

set_option linter.unusedSectionVars false

namespace FactorCounting.RW

open FactorCounting.Gen (DivMap)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

variable {ρ : ℕ → ℕ → Prop} [DecidableRel ρ] [IsDivRel ρ] {g : ℕ → ℕ}

/-- `PC v ≤ hC 1 + ∑_{e ∈ [2, W], e ∣ v, e ≠ v} hC e` for `v ≤ W`. -/
lemma PC_le_sum (hg : DivMap g) {T N W v : ℕ} (hvW : v ≤ W) (hv : 1 ≤ v) :
    PC ρ g T N v ≤ hC ρ g T N 1 + ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), hC ρ g T N e := by
  classical
  unfold PC
  have h1 : 1 ∉ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v) := by simp
  rw [← sum_insert (f := fun e => hC ρ g T N e) h1]
  unfold hC
  rw [card_eq_sum_card_fiberwise (f := fun t => g (c ρ g t))
    (t := insert 1 ((Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v)))]
  · apply sum_le_sum
    intro e _
    apply card_le_card
    intro t ht
    simp only [mem_filter] at ht ⊢
    exact ⟨ht.1.1, ht.2⟩
  · intro t ht
    simp only [coe_filter, Set.mem_ofPred_eq] at ht
    obtain ⟨_, hd, hne⟩ := ht
    have hpos := cl_pos (ρ := ρ) hg t
    have hle : g (c ρ g t) ≤ v := Nat.le_of_dvd (by omega) (IsDivRel.dvd (ρ := ρ) hd)
    simp only [coe_insert, coe_filter, Set.mem_insert_iff, Set.mem_ofPred_eq, mem_Icc]
    by_cases h1 : g (c ρ g t) = 1
    · exact Or.inl h1
    · exact Or.inr ⟨⟨by omega, by omega⟩, IsDivRel.dvd (ρ := ρ) hd, hne⟩

theorem cl_theoremF_core (hg : DivMap g) {N T K E V Hh D τm : ℕ} {η : ℝ}
    (hT : 1 ≤ T) (hTN : T ≤ N) (hK : 1 ≤ K)
    (hdens : WindowDensity (fun y => Ω y < K) N E η) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hκ : η / (1 - η) * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t ≤ 1 / 2)
    (hτ : ∀ n ≤ N, (c ρ g n).divisors.card ≤ τm) (hV : τm * Hh ≤ V) (hD : 1 ≤ D)
    (hbig : 2 * (((N + 1) / (Hh + 1)) * ((N + 1) / D + 1)) ^ 2 + 2 ≤ N)
    (hVN : V ≤ N + 1) (hDN : D ≤ N + 2)
    (hH4 : 4 * ((T : ℝ) + 1 + (((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c ρ g n)) < K)).card : ℝ) +
      V * (2 * (E * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t +
      3 * ((((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c ρ g n)) < K)).card : ℝ) + 1)))) < N)
    (hH5 : (T : ℝ) + 1 + D * (2 * (E * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t +
      3 * ((((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c ρ g n)) < K)).card : ℝ) + 1))) ≤ Hh)
    (hH5' : T + 1 + ((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c ρ g n)) < K)).card ≤ Hh) :
    False := by
  classical
  set W := N + 1
  set Hs := ∑ t ∈ Icc 2 W, (1 : ℝ) / t
  set X := ((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c ρ g n)) < K)).card
  set κ := η / (1 - η)
  have h1η : (0 : ℝ) < 1 - η := by linarith
  have hκ0 : 0 ≤ κ := div_nonneg hη0 h1η.le
  have hHs0 : 0 ≤ Hs := sum_nonneg fun t _ => by positivity
  set h : ℕ → ℝ := fun v => (hC ρ g T N v : ℝ)
  set h1 : ℝ := (hC ρ g T N 1 : ℝ)
  -- class-1 visits are low
  have hh1 : hC ρ g T N 1 ≤ X := by
    unfold hC; apply card_le_card; intro t ht
    simp only [mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩; rw [ht.2, cardFactors_one]; omega
  have hh1R : h1 ≤ X := by simp only [h1]; exact_mod_cast hh1
  set a : ℕ → ℝ := fun v => κ * h1 + E + 2 * (xC ρ g K T N v : ℝ)
  have hrec : ∀ v ∈ Icc 2 W, h v ≤ κ * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e + a v := by
    intro v hv
    rw [mem_Icc] at hv
    have hwd := cl_window_density (ρ := ρ) hg (v := v) hTN hη0 hη hdens
    have hP := PC_le_sum (ρ := ρ) (T := T) (N := N) hg hv.2 (by omega)
    have hPR : (PC ρ g T N v : ℝ) ≤ h1 + ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e := by
      simp only [h1, h]; exact_mod_cast hP
    have := mul_le_mul_of_nonneg_left hPR hκ0
    simp only [h, a]
    nlinarith
  have hS := weighted_sum hκ0 hκ h a (fun v => by positivity) hrec
  set S := ∑ v ∈ Icc 2 W, h v / v
  have hS0 : 0 ≤ S := sum_nonneg fun v _ => by positivity
  -- Σ_v xC ≤ X + 1
  have hXsum : ∑ v ∈ Icc 2 W, (xC ρ g K T N v : ℝ) ≤ X + 1 := by
    have h1' : ∑ v ∈ Icc 2 W, xC ρ g K T N v ≤
        ((Ico (T + 1) (N + 1)).filter (fun t => Ω (g (c ρ g (t + 1))) < K)).card := by
      unfold xC
      rw [← card_biUnion]
      · apply card_le_card; intro t ht
        simp only [mem_biUnion, mem_filter] at ht ⊢
        obtain ⟨_, _, htW, _, hlow⟩ := ht; exact ⟨htW, hlow⟩
      · intro v _ w _ hvw
        rw [Function.onFun, disjoint_filter]
        intro t _ h1 h2; exact hvw (h1.1.symm.trans h2.1)
    have h2' : ((Ico (T + 1) (N + 1)).filter (fun t => Ω (g (c ρ g (t + 1))) < K)).card ≤ X + 1 := by
      have hsub : (Ico (T + 1) (N + 1)).filter (fun t => Ω (g (c ρ g (t + 1))) < K) ⊆
          insert N (((Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c ρ g n)) < K)).image (fun n => n - 1)) := by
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
        have := card_image_le (s := (Ico (T + 1) (N + 1)).filter (fun n => Ω (g (c ρ g n)) < K))
          (f := fun n => n - 1)
        omega))
    have : (∑ v ∈ Icc 2 W, xC ρ g K T N v : ℕ) ≤ X + 1 := h1'.trans h2'
    exact_mod_cast this
  have hA : ∑ v ∈ Icc 2 W, a v / v ≤ E * Hs + 3 * (X + 1) := by
    calc ∑ v ∈ Icc 2 W, a v / v
        = (κ * h1 + E) * Hs + 2 * ∑ v ∈ Icc 2 W, (xC ρ g K T N v : ℝ) / v := by
          simp only [a, Hs]
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl; intro v _; ring
      _ ≤ (κ * h1 + E) * Hs + 2 * ∑ v ∈ Icc 2 W, (xC ρ g K T N v : ℝ) := by
          gcongr with v hv
          have hv1 : (1 : ℝ) ≤ v := by
            have := (mem_Icc.mp hv).1; exact_mod_cast (by omega : 1 ≤ v)
          exact div_le_self (by positivity) hv1
      _ ≤ E * Hs + 3 * (X + 1) := by
          have e1 : (κ * h1 + E) * Hs = h1 * (κ * Hs) + E * Hs := by ring
          have e2 : h1 * (κ * Hs) ≤ h1 * (1 / 2) :=
            mul_le_mul_of_nonneg_left hκ (by positivity)
          have hX0 : (0 : ℝ) ≤ X := by positivity
          nlinarith
  set Sb : ℝ := 2 * (E * Hs + 3 * (X + 1))
  have hSb : S ≤ Sb := by have := hS; simp only [Sb]; linarith
  have hhv : ∀ v ∈ Icc 2 W, (hC ρ g T N v : ℝ) ≤ v * Sb := by
    intro v hv
    have hvpos : (0 : ℝ) < v := by have := (mem_Icc.mp hv).1; exact_mod_cast (by omega : 0 < v)
    have : (hC ρ g T N v : ℝ) / v ≤ S :=
      single_le_sum (f := fun v => h v / v) (fun w _ => by positivity) hv
    rw [div_le_iff₀ hvpos] at this
    nlinarith
  have hSb0 : 0 ≤ Sb := le_trans hS0 hSb
  rcases cl_smallMass hg hτ hV hD hbig with hI | ⟨d, hdD, hocc⟩
  · -- (I)
    have hcount : ((range (N + 1)).filter (fun n => c ρ g n ≤ V)).card ≤
        (T + 1) + hC ρ g T N 1 + ∑ v ∈ Icc 2 V, hC ρ g T N v := by
      have hsub : (range (N + 1)).filter (fun n => c ρ g n ≤ V) ⊆
          range (T + 1) ∪ ((Ico (T + 1) (N + 1)).filter (fun t => g (c ρ g t) = 1) ∪
          (Icc 2 V).biUnion (fun v => (Ico (T + 1) (N + 1)).filter (fun t => g (c ρ g t) = v))) := by
        intro n hn
        simp only [mem_filter, mem_range] at hn
        rw [mem_union, mem_union, mem_range, mem_biUnion]
        by_cases hnT : n < T + 1
        · exact Or.inl hnT
        · right
          have hpos := cl_pos (ρ := ρ) hg n
          have hle := (cl_le hg (c_pos n)).trans hn.2
          by_cases h1 : g (c ρ g n) = 1
          · left; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h1⟩
          · right
            exact ⟨g (c ρ g n), mem_Icc.mpr ⟨by omega, hle⟩,
              mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩⟩
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      rw [card_range]
      have := card_union_le ((Ico (T + 1) (N + 1)).filter (fun t => g (c ρ g t) = 1))
        ((Icc 2 V).biUnion (fun v => (Ico (T + 1) (N + 1)).filter (fun t => g (c ρ g t) = v)))
      have := card_biUnion_le (s := Icc 2 V)
        (t := fun v => (Ico (T + 1) (N + 1)).filter (fun t => g (c ρ g t) = v))
      unfold hC
      omega
    have hsumV : (∑ v ∈ Icc 2 V, (hC ρ g T N v : ℝ)) ≤ V * S := by
      calc (∑ v ∈ Icc 2 V, (hC ρ g T N v : ℝ)) ≤ ∑ v ∈ Icc 2 V, (V : ℝ) * (h v / v) := by
            apply sum_le_sum; intro v hv
            have hvpos : (0 : ℝ) < v := by
              have := (mem_Icc.mp hv).1; exact_mod_cast (by omega : 0 < v)
            have hvV : (v : ℝ) ≤ V := by exact_mod_cast (mem_Icc.mp hv).2
            simp only [h]
            rw [mul_div_assoc', le_div_iff₀ hvpos]
            have : (0 : ℝ) ≤ hC ρ g T N v := by positivity
            nlinarith
        _ = V * ∑ v ∈ Icc 2 V, h v / v := by rw [mul_sum]
        _ ≤ V * S := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply sum_le_sum_of_subset_of_nonneg
            · intro v hv; rw [mem_Icc] at hv ⊢; omega
            · intro v _ _; positivity
    have hcR : (((range (N + 1)).filter (fun n => c ρ g n ≤ V)).card : ℝ) ≤ (T + 1) + X + V * S := by
      have := (Nat.cast_le (α := ℝ)).mpr hcount
      push_cast at this
      linarith
    have hIR : (N : ℝ) ≤ 4 * (((range (N + 1)).filter (fun n => c ρ g n ≤ V)).card : ℝ) := by
      exact_mod_cast hI
    have : (V : ℝ) * S ≤ V * Sb := mul_le_mul_of_nonneg_left hSb (by positivity)
    linarith
  · -- (II)
    have hsplit : cocc ρ g N d = cocc ρ g T d + hC ρ g T N d := cocc_split d hTN
    have hoccT : cocc ρ g T d ≤ T + 1 := by
      unfold cocc; exact (card_filter_le _ _).trans (by simp)
    rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with hd0 | hd1 | hd2
    · subst hd0
      have : cocc ρ g N 0 = 0 := by
        unfold cocc; rw [card_eq_zero, filter_eq_empty_iff]
        intro j _ hj; have := cl_pos (ρ := ρ) hg j; omega
      omega
    · subst hd1
      omega
    · have hdW : d ∈ Icc 2 W := mem_Icc.mpr ⟨hd2, by omega⟩
      have hh := hhv d hdW
      have hdD' : (d : ℝ) ≤ D := by exact_mod_cast hdD.le
      have : (d : ℝ) * Sb ≤ D * Sb := mul_le_mul_of_nonneg_right hdD' hSb0
      have hoccR : (cocc ρ g N d : ℝ) ≤ (T + 1) + d * Sb := by
        have := (Nat.cast_le (α := ℝ)).mpr hoccT
        rw [hsplit]; push_cast at this ⊢; linarith
      have : (Hh : ℝ) < cocc ρ g N d := by exact_mod_cast hocc
      linarith

end FactorCounting.RW
