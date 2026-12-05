import FactorCounting.Chain
import FactorCounting.Barrier

/-!
# The tail-minimum chain (notes/03 Prop 1.8, Thm 2.8(a)(b), Prop 2.9)

* `L n` = least value taken at a time `≥ n` (tail minimum); `L_le`, `L_spec`, `L_mono`.
* `last_occ` (NOT-H2): `L n` has a last occurrence `τ ≥ n`, after which every term is `> L n`.
* `tail_barrier` (Thm 2.8(a)): every term after `τ` satisfies `L (τ+1) ≤ D τ (F t) + 1`.
* `tail_min_heavy` (Thm 2.8(b)): `L (τ+1) ≤ D τ (L (τ+1)) + 1`.
* `chain_growth` (Prop 2.9): for consecutive last occurrences `τ₁ < τ₂`,
  `L (τ₂+1) ≤ τ₁ + P`.
-/

namespace FactorCounting

lemma exists_tail_value (n : ℕ) : ∃ v, ∃ j, n ≤ j ∧ F j = v := ⟨F n, n, le_rfl, rfl⟩

open Classical in
/-- The tail minimum. -/
noncomputable def L (n : ℕ) : ℕ := Nat.find (exists_tail_value n)

lemma L_spec (n : ℕ) : ∃ j, n ≤ j ∧ F j = L n := by
  classical exact Nat.find_spec (exists_tail_value n)

lemma L_le {n j : ℕ} (h : n ≤ j) : L n ≤ F j := by
  classical exact Nat.find_min' (exists_tail_value n) ⟨j, h, rfl⟩

lemma L_mono {n m : ℕ} (h : n ≤ m) : L n ≤ L m := by
  obtain ⟨j, hj, fj⟩ := L_spec m
  rw [← fj]; exact L_le (by omega)

/-- Under NOT-H2 the tail minimum has a last occurrence. -/
theorem last_occ (h : NotH2) (n : ℕ) :
    ∃ τ, n ≤ τ ∧ F τ = L n ∧ ∀ j, τ < j → L n < F j := by
  classical
  obtain ⟨N, hN⟩ := h (L n)
  obtain ⟨j0, hj0, fj0⟩ := L_spec n
  set S := (Finset.Icc n N).filter (fun j => F j = L n)
  have hj0N : j0 ≤ N := by by_contra hc; exact hN j0 (by omega) fj0
  have hS : S.Nonempty := ⟨j0, by simp [S, hj0, hj0N, fj0]⟩
  have hmem0 : S.max' hS ∈ S := S.max'_mem hS
  have hmem := Finset.mem_filter.mp hmem0
  rw [Finset.mem_Icc] at hmem
  refine ⟨S.max' hS, hmem.1.1, hmem.2, fun j hj => ?_⟩
  have hle := L_le (n := n) (j := j) (by omega)
  refine lt_of_le_of_ne hle (fun heq => ?_)
  by_cases hjN : j ≤ N
  · have : j ≤ S.max' hS := S.le_max' j
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjN⟩, heq.symm⟩)
    omega
  · exact hN j (by omega) heq.symm

/-- **Theorem 2.8(a).** After the last occurrence `τ` of a tail minimum, every term `x` already had
at least `L (τ+1) - 1` of its divisors among `F 0, …, F τ`. -/
theorem tail_barrier {τ t : ℕ} (ht : τ < t) : L (τ + 1) ≤ D τ (F t) + 1 :=
  barrier_general (fun s hs => L_le (by omega)) ht dvd_rfl

/-- **Theorem 2.8(b).** The next tail minimum `m = L (τ+1)` satisfies `m ≤ D τ m + 1`. -/
theorem tail_min_heavy (τ : ℕ) : L (τ + 1) ≤ D τ (L (τ + 1)) + 1 := by
  obtain ⟨t, ht, ft⟩ := L_spec (τ + 1)
  have := tail_barrier (τ := τ) (t := t) (by omega)
  rwa [ft] at this

/-- **Prop 2.9 (chain growth).** Under NOT-H2 there is `P` such that: if `τ₁ ≥ 1` is the last
occurrence of `L n` and `τ₂` the last occurrence of `L (τ₁+1)`, then `L (τ₂+1) ≤ τ₁ + P`. -/
theorem chain_growth (h : NotH2) : ∃ P, ∀ n τ₁ τ₂, 1 ≤ τ₁ →
    F τ₁ = L n → (∀ j, τ₁ < j → L n < F j) →
    τ₁ < τ₂ → F τ₂ = L (τ₁ + 1) → L (τ₂ + 1) ≤ τ₁ + P := by
  obtain ⟨P, -, hP⟩ := low_succ_le h
  refine ⟨P, fun n τ₁ τ₂ h1 _ _ h12 f2 => ?_⟩
  have hm : 0 < L (τ₁ + 1) := by obtain ⟨j, -, fj⟩ := L_spec (τ₁ + 1); rw [← fj]; exact F_pos j
  have := hP τ₁ (L (τ₁ + 1)) (L (τ₁ + 1)) τ₂ h1 h12 f2 (fun j hj => L_le (by omega)) (by omega)
  exact (L_le (le_refl (τ₂ + 1))).trans this

end FactorCounting
