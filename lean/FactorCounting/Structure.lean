import FactorCounting.Conditional
import FactorCounting.Counter
import FactorCounting.TheoremA
import FactorCounting.TailMin
import FactorCounting.Sparse
import FactorCounting.Distinct
import FactorCounting.TailHeavy

/-!
# Top-level interface: what a counterexample would have to look like

`structure_of_counterexample` collects everything proved about the hypothetical world in which
some positive integer never appears (`¬ Main`). The equivalences of `Dichotomy.lean`
(`main_iff_H2`, `main_iff_threeRecurs`, `main_iff_not_tendsto`, `dichotomy`) and Corollary B
(`main_iff_omega_liminf`) are the other half of the interface.
-/

namespace FactorCounting

open Filter ArithmeticFunction
open scoped ArithmeticFunction.Omega

theorem structure_of_counterexample (hm : ¬ Main) :
    -- every value occurs finitely often, and the terms tend to infinity
    (∀ v, ∃ N, ∀ n > N, F n ≠ v) ∧ Tendsto F atTop atTop ∧
    -- height theorem (Ω form): eventually every term has at least K prime factors
    (∀ K, ∃ T, ∀ n ≥ T, K ≤ Ω (F n)) ∧
    -- finitely many minimal values; every value ≥ 2 has a divisor in [2, B]
    (∃ B, (∀ w, IsMinimalValue w → w ≤ B) ∧
      ∀ v, (∃ t, F t = v) → 2 ≤ v → ∃ e, 2 ≤ e ∧ e ≤ B ∧ e ∣ v) ∧
    -- no value ≡ 1 mod P, and runs of consecutive successors span fewer than P - 1
    (∃ P, 2 ≤ P ∧ (∀ n, 2 ≤ F n → F n % P ≠ 1)) ∧
    (∃ P, 2 ≤ P ∧ ∀ a b v, 1 ≤ a → a ≤ b → F a = v → F b = v →
      (∀ j, a < j → j ≤ b → F j ∣ v → F j = v) → F (b + 1) + 1 < F (a + 1) + P) ∧
    -- multiplicity recursion
    (∃ P, 2 ≤ P ∧ ∀ v, 2 ≤ v → ∀ N, occ N v ≤ (P - 1) * (1 + E N v)) ∧
    -- Theorem A
    (∃ J, 1 ≤ J ∧ ∀ n, 1 ≤ n →
      F (n + 1) ≤ 2 + (F n).divisors.card * (2 * J * (F n).divisors.card) ^ (Ω (F n))) ∧
    -- early barrier at every non-value
    (∀ g, (∀ n, F n ≠ g) → ∃ T, ∀ t > T, g ≤ D T (F t)) ∧
    -- tail-minimum chain: last occurrences exist; chain growth
    (∀ n, ∃ τ, n ≤ τ ∧ F τ = L n ∧ ∀ j, τ < j → L n < F j) ∧
    (∃ P, ∀ n τ₁ τ₂, 1 ≤ τ₁ → F τ₁ = L n → (∀ j, τ₁ < j → L n < F j) →
      τ₁ < τ₂ → F τ₂ = L (τ₁ + 1) → L (τ₂ + 1) ≤ τ₁ + P) := by
  have h := notH2_of_not_main hm
  obtain ⟨B, hB⟩ := minimal_le h
  obtain ⟨B', hB'⟩ := small_divisor h
  refine ⟨h, ?_, omega_eventually_ge h, ⟨max B B', fun w hw => (hB w hw).trans (le_max_left _ _),
    fun v hv hv2 => ?_⟩, no_value_one_mod h, run_bound h, occ_le_mul h, theoremA h,
    fun g hg => early_barrier_notH2 h hg, last_occ h, chain_growth h⟩
  · by_contra ht; exact hm (main_iff_not_tendsto.mpr ht)
  · obtain ⟨e, he2, heB, hed⟩ := hB' v hv hv2
    exact ⟨e, he2, heB.trans (le_max_right _ _), hed⟩

/-- Density part of the structure of a counterexample: C8, C9 and heavy tail minima. -/
theorem structure_of_counterexample_density (hm : ¬ Main) :
    (∃ P, 2 ≤ P ∧ ∀ n, 2 ≤ F n → ¬ P.Coprime (F n)) ∧
    (∃ P, 2 ≤ P ∧ ∀ N v, 1 ≤ N → 2 ≤ v →
      P.totient * (occ N v + E N v) ≤ P * E N v + P * P.totient) ∧
    (∃ P, 2 ≤ P ∧ ∀ N p a, 1 ≤ N → p.Prime → 1 ≤ a →
      P.totient ^ a * occ N (p ^ a) ≤ a * P ^ a * P.totient) ∧
    (∃ P, 2 ≤ P ∧ ∀ τ, 1 ≤ τ → 2 ≤ L (τ + 1) →
      P.totient * (L (τ + 1) - 3) ≤ P * E τ (L (τ + 1)) + P * P.totient) := by
  have h := notH2_of_not_main hm
  exact ⟨values_not_coprime h, density_bound h, tower_bound h, tail_min_heavy_C8 h⟩

end FactorCounting
