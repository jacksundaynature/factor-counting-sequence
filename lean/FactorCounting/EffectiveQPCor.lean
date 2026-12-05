import FactorCounting.EffectiveQP
import FactorCounting.DensityThree

/-!
# Corollaries of the elementary quasi-polynomial growth law (`QP.m3_quasipoly`)

* `frontier` (unconditional): every integer `j` with `1 ≤ j ≤ m3(N) + 2` occurs at some time `≤ N + 2`
  (the `i`-th 3, at time `t ≤ N`, is followed by `F (t+1) = i + 2`, `DensityThree.succ_three`; `F 0 = 1`, `F 2 = 2`).
* `frontier_quasipoly`: if `N ≥ 2^(2^1626+400)` and `λ := log₂ log₂ N ≥ 40·2^33`, then every `j ≥ 1` with
  `(j - 2) · 2^(36+12λ) ≤ 2^(log₂ N / (200000 (λ+1)²))` occurs by time `N + 4`. So the least missing value
  exceeds `N^{c/(log log N)²}`.
* `first_occurrence_quasipoly`: under the same hypotheses on `N`, every `k ≥ 1` with
  `200000 (λ+1)² (log₂ k + 37 + 12λ) ≤ log₂ N` occurs by time `N + 4`. Read as a function of `k`, the first
  occurrence of `k` is at most `k^{C (log log k)²}`.
-/

namespace FactorCounting.QP

/-- **Frontier** (unconditional). -/
theorem frontier (N j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ occ N 3 + 2) : ∃ n, n ≤ N + 2 ∧ F n = j := by
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | h3
  · exact ⟨0, by omega, F_zero⟩
  · exact ⟨2, by omega, F_two⟩
  · obtain ⟨t, htN, hFt, hocc⟩ := occ_hit (d := 3) (N := N) (y := j - 2) (by omega) (by omega)
    exact ⟨t + 1, by omega, by rw [succ_three hFt, hocc]; omega⟩

/-- **Frontier, quasi-polynomial.** -/
theorem frontier_quasipoly (N : ℕ) (hNF : 2 ^ (2 ^ 1626 + 400) ≤ N)
    (hlam : 40 * 2 ^ 33 ≤ Nat.log 2 (Nat.log 2 N)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj : (j - 2) * 2 ^ (36 + 12 * Nat.log 2 (Nat.log 2 N)) ≤
      2 ^ (Nat.log 2 N / (200000 * (Nat.log 2 (Nat.log 2 N) + 1) ^ 2))) :
    ∃ n, n ≤ N + 4 ∧ F n = j := by
  have hm := m3_quasipoly N hNF hlam
  clear hNF
  set a := 36 + 12 * Nat.log 2 (Nat.log 2 N)
  set g := Nat.log 2 N / (200000 * (Nat.log 2 (Nat.log 2 N) + 1) ^ 2)
  have hjR : ((j - 2 : ℕ) : ℝ) * (2 : ℝ) ^ a ≤ (2 : ℝ) ^ g := by exact_mod_cast hj
  have hlt : ((j - 2 : ℕ) : ℝ) * (2 : ℝ) ^ a < (2 : ℝ) ^ a * occ (N + 2) 3 := by
    have := hjR.trans_lt hm; linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have : ((j - 2 : ℕ) : ℝ) < occ (N + 2) 3 := by
    rw [mul_comm] at hlt; exact lt_of_mul_lt_mul_left hlt hpos.le
  have : j - 2 < occ (N + 2) 3 := by exact_mod_cast this
  obtain ⟨n, hn, hF⟩ := frontier (N + 2) j hj1 (by omega)
  exact ⟨n, by omega, hF⟩

/-- **First occurrence, quasi-polynomial.** -/
theorem first_occurrence_quasipoly (N : ℕ) (hNF : 2 ^ (2 ^ 1626 + 400) ≤ N)
    (hlam : 40 * 2 ^ 33 ≤ Nat.log 2 (Nat.log 2 N)) (k : ℕ) (hk : 1 ≤ k)
    (hkN : 200000 * (Nat.log 2 (Nat.log 2 N) + 1) ^ 2 *
      (Nat.log 2 k + 37 + 12 * Nat.log 2 (Nat.log 2 N)) ≤ Nat.log 2 N) :
    ∃ n, n ≤ N + 4 ∧ F n = k := by
  refine frontier_quasipoly N hNF hlam k hk ?_
  clear hNF
  set lam := Nat.log 2 (Nat.log 2 N)
  set D := 200000 * (lam + 1) ^ 2
  have hD : 0 < D := by positivity
  have hg : Nat.log 2 k + 37 + 12 * lam ≤ Nat.log 2 N / D := by
    rw [Nat.le_div_iff_mul_le hD]; rw [mul_comm]; exact hkN
  have hk2 : k - 2 ≤ 2 ^ (Nat.log 2 k + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k; omega
  calc (k - 2) * 2 ^ (36 + 12 * lam) ≤ 2 ^ (Nat.log 2 k + 1) * 2 ^ (36 + 12 * lam) :=
        Nat.mul_le_mul_right _ hk2
    _ = 2 ^ (Nat.log 2 k + 37 + 12 * lam) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (Nat.log 2 N / D) := Nat.pow_le_pow_right (by norm_num) hg

end FactorCounting.QP
