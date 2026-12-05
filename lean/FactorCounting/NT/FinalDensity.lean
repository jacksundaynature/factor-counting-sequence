import FactorCounting.NT.DensityWindow
import FactorCounting.NT.Growth

/-!
# Discharging the density hypothesis of `main_of_density` (Final.lean)

Along `N = M ^ 100` with threshold `E = M`:

  def Kf (M : ℕ) : ℕ := if (Kd (M ^ 100)) ^ 5 ≤ 100 * Nat.log 2 M + 100 then Kd (M ^ 100) else 0
  theorem hKf : ∀ M, (Kf M) ^ 5 ≤ 100 * Nat.log 2 M + 100
  theorem hdensf : ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1/2 ∧
      η * (1 + Real.log ((M : ℝ) ^ 100 + 1)) ≤ 1/4 ∧
      WindowDensity (fun y => Ω y < Kf M) (M ^ 100) M η

so that `main_of_density Kf hKf hdensf : Main`.
-/

namespace FactorCounting.NT

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def Kf (M : ℕ) : ℕ :=
  if (Kd (M ^ 100)) ^ 5 ≤ 100 * Nat.log 2 M + 100 then Kd (M ^ 100) else 0

theorem hKf : ∀ M, (Kf M) ^ 5 ≤ 100 * Nat.log 2 M + 100 := by
  intro M
  unfold Kf
  split_ifs with h
  · exact h
  · simp

lemma log_pow100_lt (M : ℕ) : Nat.log 2 (M ^ 100) < 100 * (Nat.log 2 M + 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have h2 : M ^ 100 < 2 ^ (100 * (Nat.log 2 M + 1)) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left h1 (by norm_num)
  exact Nat.log_lt_of_lt_pow (by positivity) h2

lemma log_le_log_pow100 (M : ℕ) : Nat.log 2 M ≤ Nat.log 2 (M ^ 100) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  exact Nat.log_mono_right (Nat.le_self_pow (by norm_num) M)

/-- eventually the `if` in `Kf` is taken. -/
lemma Kf_eventually : ∃ M0, ∀ M, M0 ≤ M → Kf M = Kd (M ^ 100) := by
  obtain ⟨T0, hT0⟩ := Growth.eventually_mul_poly_le_two_pow (8000 ^ 5) 5
  refine ⟨2 ^ (2 ^ (T0 + 1)), fun M hM => ?_⟩
  unfold Kf
  rw [if_pos]
  set ℓ := Nat.log 2 (M ^ 100)
  set t := Nat.log 2 ℓ
  have hlogM : 2 ^ (T0 + 1) ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) hM
  have hℓ : 2 ^ (T0 + 1) ≤ ℓ := le_trans hlogM (log_le_log_pow100 M)
  have ht : T0 + 1 ≤ t := Nat.le_log_of_pow_le (by norm_num) hℓ
  have hpos : 0 < 2 ^ (T0 + 1) := by positivity
  have h2t : 2 ^ t ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
  have hpoly := hT0 t (by omega)
  have hKd : Kd (M ^ 100) = 8000 * t := by unfold Kd jd; ring
  rw [hKd]
  have h5 : (8000 * t) ^ 5 ≤ 8000 ^ 5 * (t + 1) ^ 5 := by
    rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)
  have hlt := log_pow100_lt M
  omega

theorem hdensf : ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 / 2 ∧
    η * (1 + Real.log ((M : ℝ) ^ 100 + 1)) ≤ 1 / 4 ∧
    FactorCounting.WindowDensity (fun y => Ω y < Kf M) (M ^ 100) M η := by
  obtain ⟨N0, hN0⟩ := windowDensity_eventually
  obtain ⟨M1, hM1⟩ := Kf_eventually
  refine ⟨N0 + M1 + 8, fun M hM => ?_⟩
  have hMN : N0 ≤ M ^ 100 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
  obtain ⟨hW, hη0, hηlog⟩ := hN0 (M ^ 100) hMN
  have hKf : Kf M = Kd (M ^ 100) := hM1 M (by omega)
  refine ⟨etaD (M ^ 100), hη0, ?_, ?_, ?_⟩
  · have : etaD (M ^ 100) * (1 + Real.log (((M ^ 100 : ℕ) : ℝ) + 1)) ≤ 1 / 4 := hηlog
    have hlog0 : 0 ≤ Real.log (((M ^ 100 : ℕ) : ℝ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ ((M ^ 100 : ℕ) : ℝ) := by positivity
      linarith)
    nlinarith
  · have : etaD (M ^ 100) * (1 + Real.log (((M ^ 100 : ℕ) : ℝ) + 1)) ≤ 1 / 4 := hηlog
    push_cast at this
    exact this
  · -- monotonicity in the threshold: Ed (M^100) ≤ M
    have hEd : Ed (M ^ 100) ≤ M := by
      unfold Ed
      have h1 : Nat.log 2 (M ^ 100) / 100 ≤ Nat.log 2 M := by
        have := log_pow100_lt M; omega
      calc 2 ^ (Nat.log 2 (M ^ 100) / 100) ≤ 2 ^ Nat.log 2 M := Nat.pow_le_pow_right (by norm_num) h1
        _ ≤ M := Nat.pow_log_le_self 2 (by omega)
    rw [hKf]
    intro a H ha haH hMH
    exact hW a H ha haH (le_trans hEd hMH)

end FactorCounting.NT
