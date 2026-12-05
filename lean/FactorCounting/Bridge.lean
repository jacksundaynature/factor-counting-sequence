import OMAStatements.S_mo_376929
import FactorCounting.Dichotomy

/-!
# Bridge to the official statement `OMA.S_mo_376929` (statements/mo-376929.lean)

The definitions in `FactorCounting.Basic` are verbatim copies; here we prove they agree, so
`FactorCounting.Main` is literally the official proposition `∀ m, 1 ≤ m → ∃ n, OMA.S_mo_376929.F n = m`.
-/

namespace FactorCounting

theorem pre_eq_official (n : ℕ) : pre n = OMA.S_mo_376929.pre n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pre, OMA.S_mo_376929.pre, ih]; rfl

theorem F_eq_official : F = OMA.S_mo_376929.F := funext fun n => by
  rw [F, OMA.S_mo_376929.F, pre_eq_official]

theorem main_iff_official : Main ↔ ∀ m : ℕ, 1 ≤ m → ∃ n, OMA.S_mo_376929.F n = m := by
  unfold Main; rw [F_eq_official]

end FactorCounting
