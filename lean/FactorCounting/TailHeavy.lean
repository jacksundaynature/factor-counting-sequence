import FactorCounting.Density
import FactorCounting.TailMin

/-!
# Tail minima have heavy proper divisors (notes/03 Theorem 2.8(c)), under NOT-H2

`tail_min_heavy_C8`: with `P` from C8 (`density_bound`), for every time `τ ≥ 1`, the next tail
minimum `m = L (τ+1)` satisfies `φ(P) (m − 3) ≤ P · E τ m + P · φ(P)`, i.e. the proper divisors
`> 1` of `m` have occurred at least `(φ(P)/P)(m − 3) − φ(P)` times by time `τ`.
-/

namespace FactorCounting

theorem tail_min_heavy_C8 (h : NotH2) : ∃ P, 2 ≤ P ∧ ∀ τ, 1 ≤ τ → 2 ≤ L (τ + 1) →
    P.totient * (L (τ + 1) - 3) ≤ P * E τ (L (τ + 1)) + P * P.totient := by
  obtain ⟨P, hP2, hP⟩ := density_bound h
  refine ⟨P, hP2, fun τ hτ hm => ?_⟩
  have h1 := tail_min_heavy τ
  have h2 := D_eq_two_add_occ_add_E hτ hm
  have h3 := hP τ (L (τ + 1)) hτ hm
  have : L (τ + 1) - 3 ≤ occ τ (L (τ + 1)) + E τ (L (τ + 1)) := by omega
  exact (Nat.mul_le_mul_left _ this).trans h3

end FactorCounting
