import FactorCounting.NT.Density
import FactorCounting.WindowCounter

/-!
# Interface: the density lemma in the `WindowDensity` / `smallDiv` forms (L5 → L6, L8)

* `recip_smallDiv_le`: Rankin + Euler product for exactly `∑ d ∈ smallDiv D j, 1/d`
  (plugs into `windowDensity_of_smallDiv`).
* `windowDensity_eventually`: for all large `N`,
  `WindowDensity (fun y => Ω y < Kd N) N (Ed N) η` with `η = 1/(4(log₂N + 1))`, `0 ≤ η`,
  and `η * (1 + Real.log (N + 1)) ≤ 1/4`.
-/

namespace FactorCounting.NT

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

theorem recip_smallDiv_le {j D mm : ℕ} (hmm : 1 ≤ mm) (hD : D ≤ 2 ^ mm) :
    ∑ d ∈ FactorCounting.smallDiv D j, (1 / (d : ℝ)) ≤
      (2 / 3 : ℝ) ^ j * (4 * Real.exp 12 * (mm : ℝ) ^ 12) := by
  have h : FactorCounting.smallDiv D j = Dset j D := rfl
  rw [h]
  exact recip_Dset_le hmm hD

/-- the density constant `η = 1/(4(log₂ N + 1))`. -/
noncomputable def etaD (N : ℕ) : ℝ := 1 / (4 * ((Nat.log 2 N : ℝ) + 1))

lemma etaD_nonneg (N : ℕ) : 0 ≤ etaD N := by unfold etaD; positivity

lemma etaD_log {N : ℕ} (hN : 8 ≤ N) : etaD N * (1 + Real.log ((N : ℝ) + 1)) ≤ 1 / 4 := by
  unfold etaD
  set ℓ := Nat.log 2 N
  have hlt : N + 1 ≤ 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlog : Real.log ((N : ℝ) + 1) ≤ ((ℓ : ℝ) + 1) * Real.log 2 := by
    have h1 : ((N : ℝ) + 1) ≤ (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast hlt
    calc Real.log ((N : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (ℓ + 1)) :=
          Real.log_le_log (by positivity) h1
      _ = ((ℓ : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hℓ3 : 3 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  have hℓ3r : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
  have hprod : ((ℓ : ℝ) + 1) * Real.log 2 ≤ ((ℓ : ℝ) + 1) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2.le (by positivity)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- The window density at an explicit `N ≥ 2^4000`. -/
theorem windowDensity_at (N : ℕ) (hN' : 2 ^ 4000 ≤ N) :
    FactorCounting.WindowDensity (fun y => Ω y < Kd N) N (Ed N) (etaD N) ∧ 0 ≤ etaD N ∧
      etaD N * (1 + Real.log ((N : ℝ) + 1)) ≤ 1 / 4 := by
  have hN₀ := density_at
  have hN : 2 ^ 4000 ≤ N := hN'
  have h8 : 8 ≤ N := le_trans (le_trans (by norm_num : 8 ≤ 2 ^ 3)
    (Nat.pow_le_pow_right (by norm_num) (by norm_num))) hN'
  refine ⟨?_, etaD_nonneg N, etaD_log h8⟩
  intro a H ha haH hEH
  have hset : (Finset.Ico a (a + H)).filter (fun y => ¬ (Ω y < Kd N)) =
      (Finset.Ioc (a - 1) (a - 1 + H)).filter (fun m => Kd N ≤ Ω m) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc, not_lt]; omega
  rw [hset]
  have h := hN₀ N hN (a - 1) H (by omega) hEH
  set C := ((Finset.Ioc (a - 1) (a - 1 + H)).filter (fun m => Kd N ≤ Ω m)).card
  have hr : 4 * ((Nat.log 2 N : ℝ) + 1) * C ≤ H := by exact_mod_cast h
  unfold etaD
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith


/-- The bridge in the literal form consumed by `theoremF_core` (`hdens`); note
`etaD N = 1 / (4 * ((Nat.log 2 N : ℝ) + 1))` is definitionally `NT.Sizes.ηp N`, so the remaining
hypotheses `0 ≤ η`, `η ≤ 1/2`, `η/(1-η) * Σ_{t∈[2,N+1]} 1/t ≤ 1/2` come from `NT.Sizes.eta_eventually`. -/
theorem windowDensity_eventually : ∃ N₀, ∀ N, N₀ ≤ N →
    FactorCounting.WindowDensity (fun y => Ω y < Kd N) N (Ed N) (etaD N) ∧ 0 ≤ etaD N ∧
      etaD N * (1 + Real.log ((N : ℝ) + 1)) ≤ 1 / 4 :=
  ⟨2 ^ 4000, windowDensity_at⟩

theorem windowDensity_bridge : ∃ N₀, ∀ N, N₀ ≤ N →
    FactorCounting.WindowDensity (fun y => Ω y < Kd N) N (Ed N)
      (1 / (4 * ((Nat.log 2 N : ℝ) + 1))) := by
  obtain ⟨N₀, h⟩ := windowDensity_eventually
  exact ⟨N₀, fun N hN => (h N hN).1⟩

end FactorCounting.NT
