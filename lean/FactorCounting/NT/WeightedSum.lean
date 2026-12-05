import Mathlib

/-!
# The weighted-sum lemma (notes/04 §28, L7)

Pure real analysis, independent of the sequence. For `h, a : ℕ → ℝ` with `h ≥ 0` and

  `h v ≤ κ · ∑_{e ∣ v, 1 < e < v} h e + a v`   for all `v ∈ [2, W]`,

and `κ · log W ≤ 1/2`, the weighted sum `S = ∑_{v ∈ [2, W]} h v / v` satisfies `S ≤ 2 · ∑_{v ∈ [2, W]} a v / v`.

Proof: `∑_v (1/v) ∑_{e ∣ v, 1<e<v} h e = ∑_e (h e / e) ∑_{t ≥ 2, e t ≤ W} 1/t ≤ (log W) · S`
(`∑_{t=2}^{W} 1/t ≤ log W`, from `harmonic_le_one_add_log`), so `S ≤ κ (log W) S + A ≤ S/2 + A`.

* `sum_Icc_two_one_div_le_log`: `∑_{t=2}^{W} 1/t ≤ log W`.
* `weighted_sum_le`: the lemma (hypothesis `κ · log W ≤ 1/2`).
* `weighted_sum_le'`: the same with the hypothesis `κ · (1 + log W) ≤ 1/2`.
* `sum_le_mul_of_weighted` / `le_mul_of_weighted`: for `V ≤ W`, `∑_{v ∈ [2,V]} h v ≤ V · S` and `h d ≤ d · S`.
-/

namespace FactorCounting.NT

open Finset

/-- `∑_{t=2}^{W} 1/t ≤ log W`. -/
lemma sum_Icc_two_one_div_le_log (W : ℕ) :
    ∑ t ∈ Icc 2 W, (1 : ℝ) / t ≤ Real.log W := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp
  have h1 : ((harmonic W : ℚ) : ℝ) = ∑ i ∈ Icc 1 W, (1 : ℝ) / i := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  have hset : Icc 1 W = insert 1 (Icc 2 W) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hsplit : ∑ i ∈ Icc 1 W, (1 : ℝ) / i = 1 + ∑ t ∈ Icc 2 W, (1 : ℝ) / t := by
    rw [hset, sum_insert (by simp)]; simp
  have := harmonic_le_one_add_log W
  linarith

/-- The inner sum: for `2 ≤ e`, `∑_{v ≤ W, e ∣ v, e < v} 1/v ≤ (1/e) ∑_{t=2}^{W} 1/t`. -/
lemma sum_multiples_one_div_le (W e : ℕ) (he : 2 ≤ e) :
    ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e < v), (1 : ℝ) / v
      ≤ (1 / (e : ℝ)) * ∑ t ∈ Icc 2 W, (1 : ℝ) / t := by
  set F := (Icc 2 W).filter (fun v => e ∣ v ∧ e < v) with hF
  have hepos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  -- rewrite each term as (1/e) * (1/(v/e))
  have hterm : ∀ v ∈ F, (1 : ℝ) / v = (1 / (e : ℝ)) * ((1 : ℝ) / ((v / e : ℕ) : ℝ)) := by
    intro v hv
    rw [hF, mem_filter] at hv
    obtain ⟨_, hdvd, _⟩ := hv
    have hv' : (v : ℝ) = (e : ℝ) * ((v / e : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [hv', one_div_mul_one_div]
  rw [sum_congr rfl hterm, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- reindex by t = v / e
  have hinj : Set.InjOn (fun v => v / e) (F : Set ℕ) := by
    intro v1 h1 v2 h2 heq
    simp only [hF, coe_filter, Set.mem_ofPred_eq, mem_Icc] at h1 h2
    have e1 := Nat.mul_div_cancel' h1.2.1
    have e2 := Nat.mul_div_cancel' h2.2.1
    simp only at heq
    rw [← e1, ← e2, heq]
  rw [← sum_image (f := fun t : ℕ => (1 : ℝ) / (t : ℝ)) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    rw [mem_image] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    rw [hF, mem_filter, mem_Icc] at hv
    obtain ⟨⟨_, hvW⟩, hdvd, hlt⟩ := hv
    obtain ⟨k, rfl⟩ := hdvd
    have hk : 2 ≤ k := by
      by_contra hk
      have hk' : k < 2 := by omega
      interval_cases k <;> omega
    rw [mem_Icc, Nat.mul_div_cancel_left k (by omega : 0 < e)]
    constructor
    · exact hk
    · nlinarith
  · intro t _ _; positivity

/-- **L7.** The weighted-sum lemma with `κ · log W ≤ 1/2`. -/
theorem weighted_sum_le (W : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) (h a : ℕ → ℝ) (hh : ∀ v, 0 ≤ h v)
    (hrec : ∀ v ∈ Icc 2 W, h v ≤ κ * ∑ e ∈ v.properDivisors.filter (1 < ·), h e + a v)
    (hlog : κ * Real.log W ≤ 1 / 2) :
    ∑ v ∈ Icc 2 W, h v / v ≤ 2 * ∑ v ∈ Icc 2 W, a v / v := by
  set S := ∑ v ∈ Icc 2 W, h v / v with hS
  set A := ∑ v ∈ Icc 2 W, a v / v with hA
  set L := ∑ t ∈ Icc 2 W, (1 : ℝ) / t with hL
  have hS0 : 0 ≤ S := sum_nonneg fun v _ => div_nonneg (hh v) (Nat.cast_nonneg v)
  have hL0 : 0 ≤ L := sum_nonneg fun t _ => by positivity
  have hLlog : L ≤ Real.log W := sum_Icc_two_one_div_le_log W
  -- Step 1: S ≤ κ * D + A, D = ∑_v (∑_e h e) / v
  set D := ∑ v ∈ Icc 2 W, (∑ e ∈ v.properDivisors.filter (1 < ·), h e) / v with hD
  have step1 : S ≤ κ * D + A := by
    rw [hS, hA, hD, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    have hvpos : (0 : ℝ) < v := by
      have : 2 ≤ v := (mem_Icc.mp hv).1
      exact_mod_cast (by omega : 0 < v)
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (hrec v hv) hvpos.le
  -- Step 2: D ≤ L * S (swap the double sum)
  have step2 : D ≤ L * S := by
    have hswap : D = ∑ e ∈ Icc 2 W, ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e < v), h e / v := by
      rw [hD]
      simp_rw [sum_div]
      apply sum_comm'
      intro v e
      simp only [mem_filter, mem_Icc, Nat.mem_properDivisors]
      constructor
      · rintro ⟨⟨h2, hW⟩, ⟨hdvd, hlt⟩, h1⟩
        exact ⟨⟨⟨h2, hW⟩, hdvd, hlt⟩, by omega, by omega⟩
      · rintro ⟨⟨⟨h2, hW⟩, hdvd, hlt⟩, he2, _⟩
        exact ⟨⟨h2, hW⟩, ⟨hdvd, hlt⟩, by omega⟩
    rw [hswap, hS, mul_sum]
    apply sum_le_sum
    intro e he
    have he2 : 2 ≤ e := (mem_Icc.mp he).1
    have hinner := sum_multiples_one_div_le W e he2
    have : ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e < v), h e / v
        = h e * ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e < v), (1 : ℝ) / v := by
      rw [mul_sum]; apply sum_congr rfl; intro v _; rw [mul_one_div]
    rw [this]
    calc h e * ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e < v), (1 : ℝ) / v
        ≤ h e * ((1 / (e : ℝ)) * L) := mul_le_mul_of_nonneg_left hinner (hh e)
      _ = L * (h e / e) := by ring
  -- Step 3: combine
  have hD0 : 0 ≤ D := sum_nonneg fun v _ =>
    div_nonneg (sum_nonneg fun e _ => hh e) (Nat.cast_nonneg v)
  have hκL : κ * L ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hLlog hκ) hlog
  have : S ≤ κ * (L * S) + A := le_trans step1 (by nlinarith)
  nlinarith

/-- **L7**, with the hypothesis in the form `κ · (1 + log W) ≤ 1/2`. -/
theorem weighted_sum_le' (W : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) (h a : ℕ → ℝ) (hh : ∀ v, 0 ≤ h v)
    (hrec : ∀ v ∈ Icc 2 W, h v ≤ κ * ∑ e ∈ v.properDivisors.filter (1 < ·), h e + a v)
    (hlog : κ * (1 + Real.log W) ≤ 1 / 2) :
    ∑ v ∈ Icc 2 W, h v / v ≤ 2 * ∑ v ∈ Icc 2 W, a v / v :=
  weighted_sum_le W κ hκ h a hh hrec (by nlinarith)

/-- Corollary: for `V ≤ W`, `∑_{v ∈ [2, V]} h v ≤ V · ∑_{v ∈ [2, W]} h v / v`. -/
lemma sum_le_mul_of_weighted (W V : ℕ) (hVW : V ≤ W) (h : ℕ → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ∑ v ∈ Icc 2 V, h v ≤ V * ∑ v ∈ Icc 2 W, h v / v := by
  have hsub : Icc 2 V ⊆ Icc 2 W := Icc_subset_Icc le_rfl hVW
  calc ∑ v ∈ Icc 2 V, h v ≤ ∑ v ∈ Icc 2 V, (V : ℝ) * (h v / v) := by
        apply sum_le_sum
        intro v hv
        have hv2 : 2 ≤ v := (mem_Icc.mp hv).1
        have hvV : (v : ℝ) ≤ V := by exact_mod_cast (mem_Icc.mp hv).2
        have hvpos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
        calc h v = (v : ℝ) * (h v / v) := by field_simp
          _ ≤ (V : ℝ) * (h v / v) := mul_le_mul_of_nonneg_right hvV (div_nonneg (hh v) hvpos.le)
    _ = V * ∑ v ∈ Icc 2 V, h v / v := by rw [mul_sum]
    _ ≤ V * ∑ v ∈ Icc 2 W, h v / v := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg V)
        exact sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => div_nonneg (hh v) (Nat.cast_nonneg v)

/-- Corollary: for `d ∈ [2, W]`, `h d ≤ d · ∑_{v ∈ [2, W]} h v / v`. -/
lemma le_mul_of_weighted (W d : ℕ) (hd : d ∈ Icc 2 W) (h : ℕ → ℝ) (hh : ∀ v, 0 ≤ h v) :
    h d ≤ d * ∑ v ∈ Icc 2 W, h v / v := by
  have hd2 : 2 ≤ d := (mem_Icc.mp hd).1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsingle : h d / d ≤ ∑ v ∈ Icc 2 W, h v / v :=
    single_le_sum (f := fun v => h v / v) (fun v _ => div_nonneg (hh v) (Nat.cast_nonneg v)) hd
  calc h d = (d : ℝ) * (h d / d) := by field_simp
    _ ≤ d * ∑ v ∈ Icc 2 W, h v / v := mul_le_mul_of_nonneg_left hsingle hdpos.le

end FactorCounting.NT

#print axioms FactorCounting.NT.weighted_sum_le
#print axioms FactorCounting.NT.weighted_sum_le'
#print axioms FactorCounting.NT.sum_le_mul_of_weighted
#print axioms FactorCounting.NT.le_mul_of_weighted
