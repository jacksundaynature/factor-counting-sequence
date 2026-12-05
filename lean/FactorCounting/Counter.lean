import FactorCounting.Multiplicity

/-!
# The counter-visit identity (notes/04 U11), unconditional

For an arbitrary integer `v`, the counter `D t v = #{j ≤ t : F j ∣ v}` moves in unit steps.
* `counter_hit`: every integer `y` with `D s v < y ≤ D N v` (`s ≤ N`) equals `D t v` for exactly one
  `t ∈ (s, N]` with `F t ∣ v`.
* `counter_hit_value`: if moreover `F t = v` then `y = F (t+1)` is a value.
* `nonvalue_count_le`: for `v ≥ 2`, the number of non-values in `(2, D N v]` is at most `E N v`
  (occurrences up to `N` of proper divisors `> 1` of `v`).
* `D_eq_two_add_occ_add_E`: `D N v = 2 + occ N v + E N v` for `N ≥ 1`, `v ≥ 2`.
-/

namespace FactorCounting

lemma D_one (v : ℕ) : D 1 v = 2 := by
  unfold D
  rw [show (Finset.range (1 + 1)).filter (fun j => F j ∣ v) = {0, 1} by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, by simp [F_zero]⟩
      · exact ⟨by omega, by simp [F_one]⟩]
  simp

/-- Existence: the counter takes every intermediate value at a divisor event. -/
theorem counter_hit_exists {v s N y : ℕ} (hsN : s ≤ N) (hy1 : D s v < y) (hy2 : y ≤ D N v) :
    ∃ t, s < t ∧ t ≤ N ∧ F t ∣ v ∧ D t v = y := by
  classical
  have ex : ∃ k, y ≤ D (s + k) v := ⟨N - s, by rw [show s + (N - s) = N by omega]; exact hy2⟩
  set k := Nat.find ex
  have hk : y ≤ D (s + k) v := Nat.find_spec ex
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hk; simp at hk; omega
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hprev : D (s + k') v < y := by
    have := Nat.find_min ex (show k' < k by omega); omega
  have hkN : k ≤ N - s := Nat.find_min' ex (by rw [show s + (N - s) = N by omega]; exact hy2)
  have hstep := D_succ (s + k') v
  rw [show s + k' + 1 = s + k by omega] at hstep
  have hdv : F (s + k) ∣ v := by
    by_contra hnd; rw [if_neg hnd] at hstep; omega
  rw [if_pos hdv] at hstep
  exact ⟨s + k, by omega, by omega, hdv, by omega⟩

/-- Uniqueness: two divisor events have different counter values. -/
theorem counter_hit_unique {v t t' : ℕ} (ht : F t ∣ v) (ht' : F t' ∣ v) (hD : D t v = D t' v) :
    t = t' := by
  by_contra hne
  wlog h : t < t' generalizing t t'
  · exact this ht' ht hD.symm (Ne.symm hne) (by omega)
  rw [D_split v h.le] at hD
  have : t' ∈ (Finset.Ico (t + 1) (t' + 1)).filter (fun j => F j ∣ v) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, ht'⟩
  have := Finset.card_pos.mpr ⟨t', this⟩
  omega

theorem counter_hit_value {v t : ℕ} (ht : F t = v) : F (t + 1) = D t v := by
  rw [F_succ, ht]

/-- `D N v = 2 + occ N v + E N v` for `N ≥ 1`, `v ≥ 2`. -/
theorem D_eq_two_add_occ_add_E {N v : ℕ} (hN : 1 ≤ N) (hv : 2 ≤ v) :
    D N v = 2 + occ N v + E N v := by
  have hsplit := D_split v hN
  rw [D_one] at hsplit
  have h1 : occ N v = ((Finset.Ico 2 (N + 1)).filter (fun j => F j = v)).card := by
    rw [occ_split v hN]
    have : occ 1 v = 0 := by
      unfold occ
      rw [Finset.card_eq_zero]
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hj; interval_cases j
      · rw [F_zero]; omega
      · rw [F_one]; omega
    rw [this]; simp
  have h2 : E N v = ((Finset.Ico 2 (N + 1)).filter
      (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1)).card := by
    unfold E
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨?_, h1⟩, h2, h3, h4⟩
      by_contra hj; interval_cases j
      · exact h4 F_zero
      · exact h4 F_one
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3⟩
  rw [hsplit, h1, h2]
  have hpart : (Finset.Ico 2 (N + 1)).filter (fun j => F j ∣ v) =
      (Finset.Ico 2 (N + 1)).filter (fun j => F j = v) ∪
      (Finset.Ico 2 (N + 1)).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hv' : F j = v
      · exact Or.inl ⟨h1, hv'⟩
      · exact Or.inr ⟨h1, h2, hv', F_ne_one h1.1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, h2 ▸ dvd_rfl⟩
      · exact ⟨h1, h2⟩
  rw [show (1 + 1 : ℕ) = 2 from rfl, hpart, Finset.card_union_of_disjoint]
  · ring
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2.2.1 h1

open Classical in
/-- **Counter-visit identity (U11).** For `v ≥ 2`, the integers in `(2, D N v]` that never occur
as terms number at most `E N v`. -/
theorem nonvalue_count_le {N v : ℕ} (hN : 1 ≤ N) :
    ((Finset.Ioc 2 (D N v)).filter (fun y => ∀ n, F n ≠ y)).card ≤ E N v := by
  classical
  -- map each non-value y to its hitting time
  have hex : ∀ y ∈ (Finset.Ioc 2 (D N v)).filter (fun y => ∀ n, F n ≠ y),
      ∃ t, 1 < t ∧ t ≤ N ∧ F t ∣ v ∧ D t v = y := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hy
    exact counter_hit_exists hN (by rw [D_one]; omega) hy.1.2
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ (Finset.Ioc 2 (D N v)).filter (fun y => ∀ n, F n ≠ y),
      τ y ∈ (Finset.range (N + 1)).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1) := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := hτ y hy
    simp only [Finset.mem_filter] at hy
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, h3, fun hv => hy.2 (τ y + 1) ?_, F_ne_one (by omega)⟩
    rw [counter_hit_value hv, h4]
  have hinj : Set.InjOn τ ((Finset.Ioc 2 (D N v)).filter (fun y => ∀ n, F n ≠ y) : Set ℕ) := by
    intro a ha b hb hab
    rw [← (hτ a ha).2.2.2, ← (hτ b hb).2.2.2, hab]
  exact Finset.card_le_card_of_injOn τ hmaps hinj

end FactorCounting
