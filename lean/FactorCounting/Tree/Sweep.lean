import FactorCounting.Tree.Zigzag

/-!
# The sweep phase of an epoch (notes/05 §11.2, step 1)

Window `[L, Hi]`, `Hi ≤ 2 (L - 1)`, top `Uc` with `L + 1 ≤ Uc < Hi`.
`SweepInv σ0 u σ`: at time `σ` the term is `u`, `cnt u = u`, `cnt w = u - 1` on `(u, Uc)`,
`cnt Uc = u`, `cnt w = Uc` on `[L, u)`, counts of values with no ancestor in `[L, Uc]` are those of
time `σ0`, and the terms in `(σ0, σ]` lie in `[L, Uc]`.

`sweep`: from `SweepInv σ0 L σ0`, there is `ρ ≥ σ0` with `T ρ = Uc`, `T (ρ+1) = Uc + 1`,
`cnt ρ Uc = Uc + 1`, `cnt ρ w = Uc` on `[L, Uc)`, frame, and terms in `(σ0, ρ]` in `[L, Uc]`.
-/

namespace FactorCounting.Tree

def SweepInv (L Hi Uc σ0 u σ : ℕ) : Prop :=
  T σ = u ∧ cnt σ u = u ∧ (∀ w, u < w → w < Uc → cnt σ w = u - 1) ∧ cnt σ Uc = u ∧
  (∀ w, L ≤ w → w < u → cnt σ w = Uc) ∧
  (∀ y, (∀ x, L ≤ x → x ≤ Uc → ¬ anc x y) → cnt σ y = cnt σ0 y) ∧
  (∀ j, σ0 < j → j ≤ σ → L ≤ T j ∧ T j ≤ Uc) ∧ σ0 ≤ σ

lemma sweep_step {L Hi Uc σ0 u σ : ℕ} (hHi : Hi ≤ 2 * (L - 1)) (hUc : Uc < Hi) (hLu : L ≤ u)
    (hu : u + 1 < Uc) (hS : SweepInv L Hi Uc σ0 u σ) : ∃ σ', SweepInv L Hi Uc σ0 (u + 1) σ' := by
  obtain ⟨hT, hcu, hreg, hcU, hlow, hfr, hterms, hσ⟩ := hS
  -- the second visit to u
  have hT1 : T (σ + 1) = u := by rw [T_succ, hT, hcu]
  have hL1 : L ≤ T (σ + 1) := by rw [hT1]; exact hLu
  have c1 : ∀ y, y ≤ Hi → y ≠ u → cnt (σ + 1) y = cnt σ y := fun y hy hne =>
    cnt_succ_window hHi hL1 hy (by rw [hT1]; exact Ne.symm hne)
  have c1u : cnt (σ + 1) u = u + 1 := by rw [cnt_succ_of_eq hT1, hcu]
  -- zigzag with hub u over [u+1, Uc]
  obtain ⟨zT, zT2, zh, zreg, zU, zfr, zterms⟩ := zigzag (L := L) (Hi := Hi) (h := u) (a := u + 1)
    (U := Uc) (τ := σ + 1) hHi (by omega) (by omega) hUc.le hLu (by omega) (Or.inl (by omega)) hT1 c1u
    (fun w h1 h2 => by rw [c1 w (by omega) (by omega), hreg w (by omega) h2])
    (by rw [c1 Uc hUc.le (by omega), hcU])
  set σ' := σ + 1 + 2 * (Uc - (u + 1)) + 1
  have hT2 : T (σ' + 1) = u + 1 := by rw [show σ' + 1 = σ + 1 + 2 * (Uc - (u + 1)) + 2 by omega]; exact zT2
  have hL2 : L ≤ T (σ' + 1) := by rw [hT2]; omega
  have c2 : ∀ y, y ≤ Hi → y ≠ u + 1 → cnt (σ' + 1) y = cnt σ' y := fun y hy hne =>
    cnt_succ_window hHi hL2 hy (by rw [hT2]; exact Ne.symm hne)
  refine ⟨σ' + 1, hT2, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [cnt_succ_of_eq hT2, zreg (u + 1) le_rfl (by omega)]
  · intro w h1 h2
    rw [c2 w (by omega) (by omega), zreg w (by omega) h2]; omega
  · rw [c2 Uc hUc.le (by omega), zU]
  · intro w h1 h2
    rw [c2 w (by omega) (by omega)]
    by_cases hw : w = u
    · rw [hw, zh]
    · rw [zfr w (fun ha => hw (window_anc hHi hLu (by omega) ha).symm)
        (fun x hx1 _ ha => by have := window_anc hHi (by omega) (by omega) ha; omega),
        c1 w (by omega) hw, hlow w h1 (by omega)]
  · intro y hy
    rw [cnt_succ_of_not (by rw [hT2]; exact hy (u + 1) (by omega) (by omega)),
      zfr y (hy u hLu (by omega)) (fun x h1 h2 => hy x (by omega) h2),
      cnt_succ_of_not (by rw [hT1]; exact hy u hLu (by omega)), hfr y hy]
  · intro j h1 h2
    rcases (show j ≤ σ ∨ j = σ + 1 ∨ (σ + 1 < j ∧ j ≤ σ') ∨ j = σ' + 1 by omega) with hj | rfl | hj | rfl
    · exact hterms j h1 hj
    · rw [hT1]; exact ⟨hLu, by omega⟩
    · rcases zterms j hj.1 hj.2 with h' | h'
      · rw [h']; exact ⟨hLu, by omega⟩
      · exact ⟨by omega, h'.2⟩
    · rw [hT2]; exact ⟨by omega, by omega⟩

lemma sweep_last {L Hi Uc σ0 σ : ℕ} (hHi : Hi ≤ 2 * (L - 1)) (hUc : Uc < Hi) (hLu : L + 1 ≤ Uc)
    (hS : SweepInv L Hi Uc σ0 (Uc - 1) σ) :
    ∃ ρ, T ρ = Uc ∧ T (ρ + 1) = Uc + 1 ∧ cnt ρ Uc = Uc + 1 ∧
      (∀ w, L ≤ w → w < Uc → cnt ρ w = Uc) ∧
      (∀ y, (∀ x, L ≤ x → x ≤ Uc → ¬ anc x y) → cnt ρ y = cnt σ0 y) ∧
      (∀ j, σ0 < j → j ≤ ρ → L ≤ T j ∧ T j ≤ Uc) ∧ σ0 ≤ ρ := by
  obtain ⟨hT, hcu, _, hcU, hlow, hfr, hterms, hσ⟩ := hS
  set u := Uc - 1
  have hT1 : T (σ + 1) = u := by rw [T_succ, hT, hcu]
  have hL1 : L ≤ T (σ + 1) := by rw [hT1]; omega
  have c1 : ∀ y, y ≤ Hi → y ≠ u → cnt (σ + 1) y = cnt σ y := fun y hy hne =>
    cnt_succ_window hHi hL1 hy (by rw [hT1]; exact Ne.symm hne)
  have c1u : cnt (σ + 1) u = u + 1 := by rw [cnt_succ_of_eq hT1, hcu]
  -- step to Uc
  have hT2 : T (σ + 2) = Uc := by rw [T_succ, hT1, c1u]; omega
  have hL2 : L ≤ T (σ + 1 + 1) := by rw [hT2]; omega
  have c2 : ∀ y, y ≤ Hi → y ≠ Uc → cnt (σ + 2) y = cnt (σ + 1) y := fun y hy hne =>
    cnt_succ_window hHi hL2 hy (by rw [hT2]; exact Ne.symm hne)
  have c2U : cnt (σ + 2) Uc = Uc := by
    rw [show σ + 2 = σ + 1 + 1 by omega, cnt_succ_of_eq hT2, c1 Uc hUc.le (by omega), hcU]; omega
  -- Uc again
  have hT3 : T (σ + 3) = Uc := by rw [T_succ, hT2, c2U]
  have hL3 : L ≤ T (σ + 2 + 1) := by rw [hT3]; omega
  have c3 : ∀ y, y ≤ Hi → y ≠ Uc → cnt (σ + 3) y = cnt (σ + 2) y := fun y hy hne =>
    cnt_succ_window hHi hL3 hy (by rw [hT3]; exact Ne.symm hne)
  have c3U : cnt (σ + 3) Uc = Uc + 1 := by
    rw [show σ + 3 = σ + 2 + 1 by omega, cnt_succ_of_eq hT3, c2U]
  refine ⟨σ + 3, hT3, by rw [T_succ, hT3, c3U], c3U, ?_, ?_, ?_, by omega⟩
  · intro w h1 h2
    rw [c3 w (by omega) (by omega), c2 w (by omega) (by omega)]
    by_cases hw : w = u
    · rw [hw, c1u]; omega
    · rw [c1 w (by omega) hw, hlow w h1 (by omega)]
  · intro y hy
    rw [cnt_succ_of_not (by rw [hT3]; exact hy Uc (by omega) le_rfl),
      cnt_succ_of_not (by rw [show σ + 1 + 1 = σ + 2 by omega, hT2]; exact hy Uc (by omega) le_rfl),
      cnt_succ_of_not (by rw [hT1]; exact hy u (by omega) (by omega)), hfr y hy]
  · intro j h1 h2
    rcases (show j ≤ σ ∨ j = σ + 1 ∨ j = σ + 2 ∨ j = σ + 3 by omega) with hj | rfl | rfl | rfl
    · exact hterms j h1 hj
    · rw [hT1]; exact ⟨by omega, by omega⟩
    · rw [hT2]; exact ⟨by omega, le_rfl⟩
    · rw [hT3]; exact ⟨by omega, le_rfl⟩

/-- The whole sweep. -/
theorem sweep {L Hi Uc σ0 : ℕ} (hHi : Hi ≤ 2 * (L - 1)) (hUc : Uc < Hi) (hLu : L + 1 ≤ Uc)
    (hS : SweepInv L Hi Uc σ0 L σ0) :
    ∃ ρ, T ρ = Uc ∧ T (ρ + 1) = Uc + 1 ∧ cnt ρ Uc = Uc + 1 ∧
      (∀ w, L ≤ w → w < Uc → cnt ρ w = Uc) ∧
      (∀ y, (∀ x, L ≤ x → x ≤ Uc → ¬ anc x y) → cnt ρ y = cnt σ0 y) ∧
      (∀ j, σ0 < j → j ≤ ρ → L ≤ T j ∧ T j ≤ Uc) ∧ σ0 ≤ ρ := by
  have hall : ∀ m, L + m ≤ Uc - 1 → ∃ σ, SweepInv L Hi Uc σ0 (L + m) σ := by
    intro m
    induction m with
    | zero => intro _; exact ⟨σ0, hS⟩
    | succ m ih =>
      intro hm
      obtain ⟨σ, hσ⟩ := ih (by omega)
      obtain ⟨σ', h'⟩ := sweep_step hHi hUc (by omega) (by omega) hσ
      exact ⟨σ', by rw [show L + (m + 1) = L + m + 1 by omega]; exact h'⟩
  obtain ⟨σ, hσ⟩ := hall (Uc - 1 - L) (by omega)
  rw [show L + (Uc - 1 - L) = Uc - 1 by omega] at hσ
  exact sweep_last hHi hUc hLu hσ

end FactorCounting.Tree
