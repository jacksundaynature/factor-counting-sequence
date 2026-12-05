import FactorCounting.MainOfF
import FactorCounting.TheoremF
import FactorCounting.NT.DensityWindow
import FactorCounting.NT.Sizes
import FactorCounting.NT.Growth

/-!
# Alternative final assembly (safety net): `main_L : Main`

Glue only. Parameters from `NT/Sizes.lean` (`L = log₂ N`): `T = 2^(4L/5)`, `V = 2^(17L/20)`, `Hh = 2^(21L/25)`,
`D = 2^(7L/10)`, `τm = 2^(L/200)`, `E = Ed N = 2^(L/100)`, `η = 1/(4(L+1))`; `K = Kd N`, `b N = 2^(L/10)`.

* `theoremF_L`: `TheoremF Kd b`. For large `N`, if fewer than `b N` indices `n ∈ (0, N]` had `Ω(F n) < Kd N`, then the
  count `X` over `(T, N]` is also `< b N`, and `theoremF_core` (with `windowDensity_bridge`, `sizes_eventually`) gives `False`.
* `main_L`: `main_of_F` with `NT.Growth.hgrow_Kd`.
-/

namespace FactorCounting

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Theorem F with `K = Kd`, `b N = 2^(log₂ N / 10)`. -/
theorem theoremF_L : TheoremF NT.Kd (fun N => 2 ^ (Nat.log 2 N / 10)) := by
  obtain ⟨N1, hdens⟩ := NT.windowDensity_bridge
  obtain ⟨N2, hsz⟩ := NT.Sizes.sizes_eventually
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N ≥ N2 := le_trans (le_max_right _ _) hN
  obtain ⟨⟨hT1, hTN, hV, hD, hVN, hDN⟩, hbig, ⟨hη0, hη, hκ⟩, hτ, h45⟩ := hsz N hN2
  by_contra hlt
  push Not at hlt
  set T := NT.Sizes.Tp N
  set X := ((Ico (T + 1) (N + 1)).filter (fun n => Ω (F n) < NT.Kd N)).card
  have hXle : X ≤ ((Ioc 0 N).filter (fun n => Ω (F n) < NT.Kd N)).card := by
    apply card_le_card
    intro n hn
    simp only [mem_filter, mem_Ico, mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have hXb : X < NT.Sizes.bp N := lt_of_le_of_lt hXle hlt
  obtain ⟨hH4, hH5⟩ := h45 X hXb
  have hτ' : ∀ n ≤ N, (F n).divisors.card ≤ NT.Sizes.τp N := fun n hn =>
    hτ (F n) (F_pos n) (le_trans (F_le n) (by omega))
  exact theoremF_core (N := N) (T := T) (K := NT.Kd N) (E := NT.Ed N) (V := NT.Sizes.Vp N)
    (Hh := NT.Sizes.Hp N) (D := NT.Sizes.Dp N) (τm := NT.Sizes.τp N) (η := NT.Sizes.ηp N)
    hT1 hTN (hdens N hN1) hη0 hη hκ hτ' hV hD hbig hVN hDN hH4 hH5

/-- **The conjecture.** Every positive integer occurs in the factor-counting sequence. -/
theorem main_L : Main :=
  main_of_F NT.Kd (fun N => 2 ^ (Nat.log 2 N / 10)) theoremF_L NT.Growth.hgrow_Kd

end FactorCounting

#print axioms FactorCounting.main_L
