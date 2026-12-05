import FactorCounting.Runs

/-!
# The multiplicity recursion under NOT-H2 (notes/04 §3.3, finite-time form)

`E N v` = number of times `j ≤ N` at which a proper divisor `> 1` of `v` occurs.

* `occ_window_le`: if no proper divisor `> 1` of `v` occurs in `(c, N]`, then `v` occurs at most
  `P - 1` times in `(c, N]`.
* `occ_le_mul` (**multiplicity recursion**): under NOT-H2 there is `P ≥ 2` with
  `occ N v ≤ (P - 1) * (1 + E N v)` for all `N` and all `v ≥ 2`.
-/

namespace FactorCounting

/-- Occurrences up to `N` of proper divisors `> 1` of `v`. -/
def E (N v : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1)).card

lemma occ_window_le {P : ℕ}
    (hP : ∀ a b v, 1 ≤ a → a ≤ b → F a = v → F b = v →
      (∀ j, a < j → j ≤ b → F j ∣ v → F j = v) → occ b v + 1 < occ a v + P)
    {c N v : ℕ} (hcN : c ≤ N)
    (hfree : ∀ j, c < j → j ≤ N → F j ∣ v → F j ≠ v → F j = 1) :
    occ N v ≤ occ c v + (P - 1) := by
  classical
  set W := (Finset.Ico (c + 1) (N + 1)).filter (fun j => F j = v) with hW
  rw [occ_split v hcN]
  rcases W.eq_empty_or_nonempty with hW0 | hWne
  · rw [← hW, hW0]; simp
  · set a := W.min' hWne
    set b := W.max' hWne
    have ha : a ∈ W := W.min'_mem hWne
    have hb : b ∈ W := W.max'_mem hWne
    simp only [hW, Finset.mem_filter, Finset.mem_Ico] at ha hb
    have hab : a ≤ b := W.min'_le_max' hWne
    -- the count of W equals occ b v - occ (a-1)... computed via splits
    have hWcount : W.card + occ c v = occ b v := by
      rw [occ_split v (show c ≤ b by omega)]
      have : (Finset.Ico (c + 1) (b + 1)).filter (fun j => F j = v) = W := by
        ext j
        simp only [hW, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have : j ≤ b := W.le_max' j (by simp only [hW, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, h3⟩)
          exact ⟨⟨h1, by omega⟩, h3⟩
      rw [this]; ring
    have hocca : occ a v = occ c v + 1 := by
      rw [occ_split v (show c ≤ a by omega)]
      congr 1
      rw [Finset.card_eq_one]
      refine ⟨a, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have : a ≤ j := W.min'_le j (by simp only [hW, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, by omega⟩, h3⟩)
        omega
      · rintro rfl; exact ⟨⟨ha.1.1, by omega⟩, ha.2⟩
    have hrun := hP a b v (by omega) hab ha.2 hb.2 (fun j hj1 hj2 hdv => by
      by_contra hne
      have h1 := hfree j (by omega) (by omega) hdv hne
      exact F_ne_one (n := j) (by have := ha.1.1; omega) h1)
    have : W.card ≤ P - 1 := by omega
    rw [← hW] at *
    omega

/-- **Multiplicity recursion.** Under NOT-H2 there is `P ≥ 2` such that every value `v ≥ 2`
satisfies `occ N v ≤ (P - 1) * (1 + E N v)` for all `N`. -/
theorem occ_le_mul (h : NotH2) : ∃ P, 2 ≤ P ∧ ∀ v, 2 ≤ v → ∀ N, occ N v ≤ (P - 1) * (1 + E N v) := by
  obtain ⟨P, hP2, hP⟩ := occ_run_bound h
  refine ⟨P, hP2, fun v hv N => ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  classical
  set Z := (Finset.range (N + 1)).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1) with hZ
  rcases Z.eq_empty_or_nonempty with hZ0 | hZne
  · -- no proper divisor so far: all occurrences form one run
    have hocc0 : occ 0 v = 0 := by
      unfold occ; simp [F_zero]; omega
    have := occ_window_le hP (c := 0) (N := N) (v := v) (Nat.zero_le _) (fun j hj1 hj2 hdv hne => by
      by_contra h1
      have : j ∈ Z := by simp [hZ]; exact ⟨by omega, hdv, hne, h1⟩
      rw [hZ0] at this; simp at this)
    have hE : 0 ≤ E N v := Nat.zero_le _
    nlinarith
  · set j0 := Z.max' hZne
    have hj0 : j0 ∈ Z := Z.max'_mem hZne
    simp only [hZ, Finset.mem_filter, Finset.mem_range] at hj0
    have hj0pos : 1 ≤ j0 := by
      by_contra h0
      have : j0 = 0 := by omega
      rw [this, F_zero] at hj0; exact hj0.2.2.2 rfl
    obtain ⟨i, hi⟩ : ∃ i, j0 = i + 1 := ⟨j0 - 1, by omega⟩
    have ih' := ih i (by omega)
    -- after j0 no proper divisor occurs
    have hwin := occ_window_le hP (c := j0) (N := N) (v := v) (by omega) (fun j hj1 hj2 hdv hne => by
      by_contra h1
      have : j ≤ j0 := Z.le_max' j (by simp [hZ]; exact ⟨by omega, hdv, hne, h1⟩)
      omega)
    -- occ at j0 equals occ at i
    have hoccj0 : occ j0 v = occ i v := by
      rw [hi, occ_succ, if_neg (by rw [← hi]; exact hj0.2.2.1)]; simp
    -- E N v = E i v + 1
    have hEN : E i v + 1 ≤ E N v := by
      unfold E
      have hsplit : (Finset.range (N + 1)).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1) ⊇
          insert j0 ((Finset.range (i + 1)).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1)) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with rfl | hj
        · exact ⟨by omega, hj0.2⟩
        · exact ⟨by omega, hj.2⟩
      have := Finset.card_le_card hsplit
      rw [Finset.card_insert_of_notMem (by simp; omega)] at this
      exact this
    have : (P - 1) * (1 + E i v) + (P - 1) ≤ (P - 1) * (1 + E N v) := by
      have : (P - 1) * (1 + E i v) + (P - 1) = (P - 1) * (1 + (E i v + 1)) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    omega

end FactorCounting
