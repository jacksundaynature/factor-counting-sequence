import FactorCounting.Final
import FactorCounting.FinalL
import FactorCounting.NT.FinalDensity
import FactorCounting.Bridge

/-!
# The factor-counting sequence contains every positive integer (MathOverflow 376929, OEIS A124056)

Two independent assemblies of the same chain (notes/04 §23, §27, §28):
* route A: `main_of_density` (Final.lean, scale `N = M^100`) with the density input
  `NT.Kf`, `NT.hKf`, `NT.hdensf` (NT/FinalDensity.lean);
* route B: `main_L` (FinalL.lean, encoding through `L = log₂ N`).

Statements:
* `main : Main` — `∀ m ≥ 1, ∃ n, F n = m` for the sequence `F` of `Basic.lean`
  (a verbatim copy of `statements/mo-376929.lean`).
* `every_positive_integer_appears`: fully self-contained form — any `G : ℕ → ℕ` with `G 0 = 1` and
  `G (n+1) = #{ j ≤ n : G j ∣ G n }` takes every positive integer value.
* `official`: the official proposition `∀ m, 1 ≤ m → ∃ n, OMA.S_mo_376929.F n = m`.
-/

namespace FactorCounting

/-- Route A. -/
theorem main : Main := main_of_density NT.Kf NT.hKf NT.hdensf

/-- Route B (independent assembly). -/
theorem main' : Main := main_L

/-- The recurrence determines the sequence. -/
theorem eq_F_of_recurrence (G : ℕ → ℕ) (h0 : G 0 = 1)
    (hs : ∀ n, G (n + 1) = ((Finset.range (n + 1)).filter (fun j => G j ∣ G n)).card) :
    ∀ n, G n = F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [h0, F_zero]
  · rw [hs n, F_succ n, D]
    congr 1
    apply Finset.filter_congr
    intro j hj
    rw [ih j (by simp at hj; omega), ih n (by omega)]

/-- **Every positive integer appears** in the sequence `G(0) = 1`,
`G(n+1) = #{ j ≤ n : G(j) ∣ G(n) }`. -/
theorem every_positive_integer_appears (G : ℕ → ℕ) (h0 : G 0 = 1)
    (hs : ∀ n, G (n + 1) = ((Finset.range (n + 1)).filter (fun j => G j ∣ G n)).card) :
    ∀ k, 1 ≤ k → ∃ n, G n = k := by
  intro k hk
  obtain ⟨n, hn⟩ := main k hk
  exact ⟨n, by rw [eq_F_of_recurrence G h0 hs n, hn]⟩

/-- The official statement of `statements/mo-376929.lean`. -/
theorem official : ∀ m : ℕ, 1 ≤ m → ∃ n, OMA.S_mo_376929.F n = m :=
  main_iff_official.mp main

end FactorCounting
