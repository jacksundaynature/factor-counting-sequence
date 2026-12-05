import FactorCounting.Frontier
import FactorCounting.Dichotomy

/-!
# The harmonic form (an internal report 2.13)

`S N = ∑_{j ≤ N} 1 / F j` (real).
* `S_ge_harmonic`: `S N ≥ H_{N+1} = ∑_{i < N+1} 1/(i+1)`; hence `S N → ∞` (`S_tendsto`).
* `Xf_eventually_gt` (under `Main`): `Xf N → ∞`.
* `main_iff_S_le` (**REPORT 2.13**): every positive integer appears iff there is `φ : ℕ → ℝ` with
  `S N ≤ φ (Xf N)` for all `N`. In particular an unconditional bound `S N ≤ C · Xf N` would prove
  the conjecture (`main_of_S_le_linear`).
-/

namespace FactorCounting

open Filter

/-- The harmonic mass of the first `N+1` terms. -/
noncomputable def S (N : ℕ) : ℝ := ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / F j

lemma S_ge_harmonic (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (1 / ((i : ℝ) + 1)) ≤ S N := by
  unfold S
  apply Finset.sum_le_sum
  intro j _
  have h1 : (0 : ℝ) < F j := by exact_mod_cast F_pos j
  have h2 : (F j : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast F_le j
  exact one_div_le_one_div_of_le h1 h2

lemma S_tendsto : Tendsto S atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have h' : Tendsto (fun N => ∑ i ∈ Finset.range (N + 1), (1 / ((i : ℝ) + 1))) atTop atTop :=
    h.comp (tendsto_add_atTop_nat 1)
  exact tendsto_atTop_mono S_ge_harmonic h'

lemma S_mono {N M : ℕ} (h : N ≤ M) : S N ≤ S M := by
  unfold S
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
  intro j _ _
  have : (0 : ℝ) < F j := by exact_mod_cast F_pos j
  positivity

lemma Xf_eventually_gt (hm : Main) (x : ℕ) : ∃ N0, ∀ N ≥ N0, x < Xf N := by
  induction x with
  | zero => exact ⟨0, fun N _ => (Xf_spec N).1⟩
  | succ x ih =>
    obtain ⟨N1, hN1⟩ := ih
    obtain ⟨t, ht⟩ := hm (x + 1) (by omega)
    refine ⟨max N1 (t + 1), fun N hN => ?_⟩
    have h1 := hN1 N (by omega)
    have h2 : Xf N ≠ x + 1 := fun h => (Xf_spec N).2 t (by omega) (by rw [ht, h])
    omega

lemma Xf_le_of_missing {m : ℕ} (hm1 : 1 ≤ m) (hmiss : ∀ n, F n ≠ m) (N : ℕ) : Xf N ≤ m := by
  classical
  exact Nat.find_min' (exists_missing N) ⟨hm1, fun j _ => hmiss j⟩

/-- **REPORT 2.13.** -/
theorem main_iff_S_le : Main ↔ ∃ φ : ℕ → ℝ, ∀ N, S N ≤ φ (Xf N) := by
  constructor
  · intro hm
    choose N0 hN0 using Xf_eventually_gt hm
    refine ⟨fun x => S (N0 x), fun N => ?_⟩
    apply S_mono
    by_contra h
    push Not at h
    have := hN0 (Xf N) N h.le
    omega
  · rintro ⟨φ, hφ⟩
    by_contra hm
    unfold Main at hm
    push Not at hm
    obtain ⟨m, hm1, hmiss⟩ := hm
    set C := ∑ x ∈ Finset.range (m + 1), max (φ x) 0
    have hbound : ∀ N, S N ≤ C := by
      intro N
      refine (hφ N).trans ?_
      have hx : Xf N ∈ Finset.range (m + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Xf_le_of_missing hm1 hmiss N))
      refine (le_max_left (φ (Xf N)) 0).trans ?_
      exact Finset.single_le_sum (f := fun x => max (φ x) 0) (fun x _ => le_max_right _ _) hx
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp S_tendsto) (C + 1)
    have := hbound N
    have := hN N le_rfl
    linarith

/-- An unconditional bound `S N ≤ C · Xf N` would prove the conjecture. -/
theorem main_of_S_le_linear (C : ℝ) (h : ∀ N, S N ≤ C * Xf N) : Main :=
  main_iff_S_le.mpr ⟨fun x => C * x, h⟩

end FactorCounting
