import Mathlib

/-!
# Weighted-sum lemma (notes/04 §28 L7; replaces the Dirichlet series)

Let `Hs W = ∑_{t ∈ [2, W]} 1/t`. If `κ ≥ 0`, `κ · Hs W ≤ 1/2`, `h ≥ 0`, and for every `v ∈ [2, W]`
`h v ≤ κ ∑_{e ∈ [2, W], e ∣ v, e ≠ v} h e + a v`, then
`∑_{v ∈ [2, W]} h v / v ≤ 2 ∑_{v ∈ [2, W]} a v / v`.
-/

namespace FactorCounting

open Finset

lemma recip_multiples_Icc (W e : ℕ) (he : 1 ≤ e) :
    ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v), (1 : ℝ) / v ≤
      (1 / e) * ∑ t ∈ Icc 2 W, (1 : ℝ) / t := by
  have hinj : Set.InjOn (· / e) ((Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    rw [← Nat.mul_div_cancel' ha.2.1, ← Nat.mul_div_cancel' hb.2.1, hab]
  have hsub : ((Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v)).image (· / e) ⊆ Icc 2 W := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    simp only [mem_filter, mem_Icc] at hv
    obtain ⟨⟨h2, hW⟩, ⟨k, rfl⟩, hne⟩ := hv
    rw [Nat.mul_div_cancel_left _ (by omega), mem_Icc]
    have hk : k ≠ 1 := by rintro rfl; simp at hne
    have hk0 : k ≠ 0 := by rintro rfl; simp at h2
    constructor
    · omega
    · exact le_trans (Nat.le_mul_of_pos_left k (by omega)) hW
  calc ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v), (1 : ℝ) / v
      = ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v), (1 / (e : ℝ)) * (1 / ((v / e : ℕ) : ℝ)) := by
        apply sum_congr rfl
        intro v hv
        have hd := (mem_filter.mp hv).2.1
        rw [one_div_mul_one_div]
        congr 1
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
    _ = (1 / (e : ℝ)) * ∑ t ∈ ((Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v)).image (· / e),
          (1 : ℝ) / t := by rw [mul_sum, sum_image hinj]
    _ ≤ (1 / e) * ∑ t ∈ Icc 2 W, (1 : ℝ) / t := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem weighted_sum {W : ℕ} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * ∑ t ∈ Icc 2 W, (1 : ℝ) / t ≤ 1 / 2) (h a : ℕ → ℝ) (hh0 : ∀ v, 0 ≤ h v)
    (hrec : ∀ v ∈ Icc 2 W,
      h v ≤ κ * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e + a v) :
    ∑ v ∈ Icc 2 W, h v / v ≤ 2 * ∑ v ∈ Icc 2 W, a v / v := by
  classical
  set Hs := ∑ t ∈ Icc 2 W, (1 : ℝ) / t
  set S := ∑ v ∈ Icc 2 W, h v / v
  set A := ∑ v ∈ Icc 2 W, a v / v
  have hS0 : 0 ≤ S := sum_nonneg fun v hv => div_nonneg (hh0 v) (by positivity)
  -- the double sum
  have hswap : ∑ v ∈ Icc 2 W, (1 / (v : ℝ)) * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e
      ≤ Hs * S := by
    calc ∑ v ∈ Icc 2 W, (1 / (v : ℝ)) * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e
        = ∑ v ∈ Icc 2 W, ∑ e ∈ Icc 2 W, (if e ∣ v ∧ e ≠ v then h e * (1 / (v : ℝ)) else 0) := by
          apply sum_congr rfl; intro v _
          rw [mul_sum, sum_filter]; apply sum_congr rfl; intro e _
          split_ifs <;> ring
      _ = ∑ e ∈ Icc 2 W, ∑ v ∈ Icc 2 W, (if e ∣ v ∧ e ≠ v then h e * (1 / (v : ℝ)) else 0) :=
          sum_comm
      _ = ∑ e ∈ Icc 2 W, h e * ∑ v ∈ (Icc 2 W).filter (fun v => e ∣ v ∧ e ≠ v), (1 : ℝ) / v := by
          apply sum_congr rfl; intro e _
          rw [mul_sum, sum_filter]
      _ ≤ ∑ e ∈ Icc 2 W, h e * ((1 / (e : ℝ)) * Hs) := by
          apply sum_le_sum; intro e he
          apply mul_le_mul_of_nonneg_left _ (hh0 e)
          exact recip_multiples_Icc W e (by simp only [mem_Icc] at he; omega)
      _ = Hs * S := by rw [mul_sum]; apply sum_congr rfl; intro e _; ring
  have hstep : S ≤ κ * (Hs * S) + A := by
    calc S = ∑ v ∈ Icc 2 W, h v * (1 / (v : ℝ)) := by
            apply sum_congr rfl; intro v _; ring
      _ ≤ ∑ v ∈ Icc 2 W, (κ * ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e + a v) *
            (1 / (v : ℝ)) := by
          apply sum_le_sum; intro v hv
          exact mul_le_mul_of_nonneg_right (hrec v hv) (by positivity)
      _ = κ * ∑ v ∈ Icc 2 W, (1 / (v : ℝ)) *
            ∑ e ∈ (Icc 2 W).filter (fun e => e ∣ v ∧ e ≠ v), h e + A := by
          rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro v _; ring
      _ ≤ κ * (Hs * S) + A := by gcongr
  have : κ * (Hs * S) ≤ S / 2 := by
    calc κ * (Hs * S) = (κ * Hs) * S := by ring
      _ ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hκ hS0
      _ = S / 2 := by ring
  linarith

end FactorCounting
