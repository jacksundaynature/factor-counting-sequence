import FactorCounting.Tree.Basic

/-!
# The zigzag pass in a window (tool for Theorem T2, notes/05 §11.2)

A *window* is an interval `[L, Hi]` with `Hi ≤ 2 (L - 1)`: two of its elements are comparable in the
ancestor order only if they are equal (`window_anc`), because a proper ancestor of `y ≤ Hi` is
`≤ y / 2 < L`.

`zigzag`: a hub `h` and a run `[a, U]` in the window, `h ∉ [a, U]`. If at time `τ` the term is `h` with
`cnt τ h = a`, `cnt τ w = h - 1` on `[a, U)`, `cnt τ U = h`, then the next `2 (U - a) + 2` terms are
`a, h, a+1, h, …, U - 1, h, U, h + 1`; at time `τ' = τ + 2 (U - a) + 1` (term `U`):
`cnt h = U`, `cnt w = h` on `[a, U)`, `cnt U = h + 1`, and every `y` that has no ancestor in
`{h} ∪ [a, U]` keeps its count.
-/

namespace FactorCounting.Tree

open Finset

lemma anc_proper_le_half {x y : ℕ} (h : anc x y) (hne : x ≠ y) : x ≤ y / 2 := by
  obtain ⟨j, hj⟩ := anc_iff.mp h
  rcases j with _ | j
  · simp at hj; exact absurd hj hne
  · rw [hj, pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (Nat.div_le_self _ _)

lemma window_anc {L Hi x y : ℕ} (hHi : Hi ≤ 2 * (L - 1)) (hx : L ≤ x) (hy : y ≤ Hi)
    (h : anc x y) : x = y := by
  by_contra hne
  have := anc_proper_le_half h hne
  have : y / 2 ≤ L - 1 := by omega
  omega

lemma cnt_succ (n y : ℕ) : cnt (n + 1) y = cnt n y + if anc (T (n + 1)) y then 1 else 0 := by
  rw [cnt_split y (Nat.le_succ n)]
  congr 1
  rw [show Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, filter_singleton]
  split_ifs <;> simp

lemma cnt_succ_of_not {n y : ℕ} (h : ¬ anc (T (n + 1)) y) : cnt (n + 1) y = cnt n y := by
  rw [cnt_succ, if_neg h]; simp

lemma cnt_succ_of_eq {n y : ℕ} (h : T (n + 1) = y) : cnt (n + 1) y = cnt n y + 1 := by
  rw [cnt_succ, if_pos (h ▸ anc_self _)]

/-- In a window, the step `n → n+1` changes only the count of the new term. -/
lemma cnt_succ_window {L Hi n y : ℕ} (hHi : Hi ≤ 2 * (L - 1)) (hx : L ≤ T (n + 1)) (hy : y ≤ Hi)
    (hne : T (n + 1) ≠ y) : cnt (n + 1) y = cnt n y :=
  cnt_succ_of_not fun ha => hne (window_anc hHi hx hy ha)

theorem zigzag {L Hi h a U τ : ℕ} (hHi : Hi ≤ 2 * (L - 1)) (hLa : L ≤ a) (haU : a ≤ U)
    (hUHi : U ≤ Hi) (hhL : L ≤ h) (hhHi : h ≤ Hi) (hh : h < a ∨ U < h)
    (hT : T τ = h) (hch : cnt τ h = a) (hreg : ∀ w, a ≤ w → w < U → cnt τ w = h - 1)
    (hcU : cnt τ U = h) :
    T (τ + 2 * (U - a) + 1) = U ∧ T (τ + 2 * (U - a) + 2) = h + 1 ∧
    cnt (τ + 2 * (U - a) + 1) h = U ∧
    (∀ w, a ≤ w → w < U → cnt (τ + 2 * (U - a) + 1) w = h) ∧
    cnt (τ + 2 * (U - a) + 1) U = h + 1 ∧
    (∀ y, ¬ anc h y → (∀ x, a ≤ x → x ≤ U → ¬ anc x y) → cnt (τ + 2 * (U - a) + 1) y = cnt τ y) ∧
    (∀ j, τ < j → j ≤ τ + 2 * (U - a) + 1 → T j = h ∨ (a ≤ T j ∧ T j ≤ U)) := by
  have hL1 : 1 ≤ L := by omega
  -- invariant at time τ + 2i
  have inv : ∀ i, i ≤ U - a →
      T (τ + 2 * i) = h ∧ cnt (τ + 2 * i) h = a + i ∧
      (∀ w, a ≤ w → w < a + i → cnt (τ + 2 * i) w = h) ∧
      (∀ w, a + i ≤ w → w < U → cnt (τ + 2 * i) w = h - 1) ∧
      cnt (τ + 2 * i) U = h ∧
      (∀ y, ¬ anc h y → (∀ x, a ≤ x → x ≤ U → ¬ anc x y) → cnt (τ + 2 * i) y = cnt τ y) ∧
      (∀ j, τ < j → j ≤ τ + 2 * i → T j = h ∨ (a ≤ T j ∧ T j < a + i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [mul_zero, add_zero]
      refine ⟨hT, hch, fun w h1 h2 => by omega, fun w h1 h2 => hreg w h1 h2, hcU,
        fun y _ _ => by trivial, fun j h1 h2 => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨hT0, hch0, hlo, hhi, hU0, hfr, hterms⟩ := ih (by omega)
      set n := τ + 2 * i
      set w0 := a + i
      -- step 1: the term w0
      have hT1 : T (n + 1) = w0 := by rw [T_succ, hT0, hch0]
      have hw0L : L ≤ T (n + 1) := by rw [hT1]; omega
      have c1 : ∀ y, y ≤ Hi → y ≠ w0 → cnt (n + 1) y = cnt n y := fun y hy hne =>
        cnt_succ_window hHi hw0L hy (by rw [hT1]; exact Ne.symm hne)
      have c1w : cnt (n + 1) w0 = h := by
        rw [cnt_succ_of_eq hT1, hhi w0 le_rfl (by omega)]; omega
      -- step 2: the hub again
      have hT2 : T (n + 2) = h := by rw [T_succ, hT1, c1w]
      have hhL' : L ≤ T (n + 1 + 1) := by rw [hT2]; exact hhL
      have c2 : ∀ y, y ≤ Hi → y ≠ h → cnt (n + 2) y = cnt (n + 1) y := fun y hy hne =>
        cnt_succ_window hHi hhL' hy (by rw [hT2]; exact Ne.symm hne)
      have c2h : cnt (n + 2) h = a + (i + 1) := by
        rw [show n + 2 = n + 1 + 1 by omega, cnt_succ_of_eq hT2,
          c1 h hhHi (by omega), hch0]; omega
      have hn2 : τ + 2 * (i + 1) = n + 2 := by omega
      rw [hn2]
      refine ⟨hT2, c2h, ?_, ?_, ?_, ?_, ?_⟩
      · intro w h1 h2
        rw [c2 w (by omega) (by omega)]
        by_cases hw : w = w0
        · rw [hw, c1w]
        · rw [c1 w (by omega) hw, hlo w h1 (by omega)]
      · intro w h1 h2
        rw [c2 w (by omega) (by omega), c1 w (by omega) (by omega), hhi w (by omega) h2]
      · rw [c2 U hUHi (by omega), c1 U hUHi (by omega), hU0]
      · intro y hy1 hy2
        rw [show n + 2 = n + 1 + 1 by omega, cnt_succ_of_not (by rw [hT2]; exact hy1),
          cnt_succ_of_not (by rw [hT1]; exact hy2 w0 (by omega) (by omega)), hfr y hy1 hy2]
      · intro j h1 h2
        rcases (show j ≤ n ∨ j = n + 1 ∨ j = n + 2 by omega) with hj | rfl | rfl
        · rcases hterms j h1 hj with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨h'.1, by omega⟩
        · rw [hT1]; exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl hT2
  obtain ⟨hT0, hch0, hlo, _, hU0, hfr, hterms⟩ := inv (U - a) le_rfl
  set n := τ + 2 * (U - a)
  have hT1 : T (n + 1) = U := by rw [T_succ, hT0, hch0]; omega
  have hUL : L ≤ T (n + 1) := by rw [hT1]; omega
  have c1 : ∀ y, y ≤ Hi → y ≠ U → cnt (n + 1) y = cnt n y := fun y hy hne =>
    cnt_succ_window hHi hUL hy (by rw [hT1]; exact Ne.symm hne)
  have c1U : cnt (n + 1) U = h + 1 := by rw [cnt_succ_of_eq hT1, hU0]
  refine ⟨hT1, ?_, ?_, ?_, c1U, ?_, ?_⟩
  · rw [show n + 2 = n + 1 + 1 by omega, T_succ, hT1, c1U]
  · rw [c1 h hhHi (by omega), hch0]; omega
  · intro w h1 h2; rw [c1 w (by omega) (by omega), hlo w h1 (by omega)]
  · intro y hy1 hy2
    rw [cnt_succ_of_not (by rw [hT1]; exact hy2 U haU le_rfl), hfr y hy1 hy2]
  · intro j h1 h2
    rcases (show j ≤ n ∨ j = n + 1 by omega) with hj | rfl
    · rcases hterms j h1 hj with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h'.1, by omega⟩
    · rw [hT1]; exact Or.inr ⟨haU, le_rfl⟩

end FactorCounting.Tree
