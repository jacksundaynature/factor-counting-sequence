import FactorCounting.Counter

/-!
# Small-successor events and the identity `m_N(4) - m_N(3) = E11_N - U_N` (an internal report 2.11)

An event of type `(a, b)` at time `n` means `occ n (F n) = a` and `E n (F n) = b` (`F n` is at its
`a`-th occurrence and `b` occurrences of its proper divisors `> 1` have been seen); for `n ≥ 2`
then `F (n+1) = 2 + a + b`.

* `occ_eq_card_succ`: for `s ≥ 3`, `occ N s = #{n ∈ [2, N) : F (n+1) = s}`.
* `occ_three_eq`: `m_N(3) = #(1,0)-events in [2, N)`.
* `occ_four_eq`: `m_N(4) = #(2,0)-events + #(1,1)-events in [2, N)`.
* `card20_add_U`: `#(2,0) + U_N = #(1,0)`, where `U_N` counts `(1,0)`-events `t < N` whose value has
  no `(2,0)`-event before `N`.
* `identity_four_three` (**REPORT 2.11**): `m_N(4) + U_N = m_N(3) + E11_N`.
-/

namespace FactorCounting

/-- Event of type `(a, b)` at time `n`. -/
def Ev (a b n : ℕ) : Prop := occ n (F n) = a ∧ E n (F n) = b

instance (a b n : ℕ) : Decidable (Ev a b n) := by unfold Ev; infer_instance

/-- Number of `(a, b)`-events at times in `[2, N)`. -/
def cnt (a b N : ℕ) : ℕ := ((Finset.Ico 2 N).filter (Ev a b)).card

lemma succ_eq_events {n : ℕ} (hn : 2 ≤ n) : F (n + 1) = 2 + occ n (F n) + E n (F n) := by
  rw [F_succ]; exact D_eq_two_add_occ_add_E (by omega) (two_le_F hn)

lemma occ_self_pos (n : ℕ) : 1 ≤ occ n (F n) := by
  unfold occ; exact Finset.card_pos.mpr ⟨n, by simp⟩

lemma occ_eq_card_succ {s : ℕ} (hs : 3 ≤ s) (N : ℕ) :
    occ N s = ((Finset.Ico 2 N).filter (fun n => F (n + 1) = s)).card := by
  unfold occ
  symm
  apply Finset.card_bij (fun n _ => n + 1)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hn.2⟩
  · intro a _ b _ h; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hj3 : 3 ≤ j := by
      by_contra h
      interval_cases j
      · rw [F_zero] at hj; omega
      · rw [F_one] at hj; omega
      · rw [F_two] at hj; omega
    refine ⟨j - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by rw [show j - 1 + 1 = j by omega]; exact hj.2⟩

lemma occ_three_eq (N : ℕ) : occ N 3 = cnt 1 0 N := by
  rw [occ_eq_card_succ (le_refl 3)]
  unfold cnt
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Ev]
  constructor
  · rintro ⟨h1, h2⟩
    have := succ_eq_events h1.1; have := occ_self_pos n
    exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    have := succ_eq_events h1.1
    exact ⟨h1, by omega⟩

lemma occ_four_eq (N : ℕ) : occ N 4 = cnt 2 0 N + cnt 1 1 N := by
  rw [occ_eq_card_succ (by norm_num : 3 ≤ 4)]
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Ev]
    constructor
    · rintro ⟨h1, h2⟩
      have := succ_eq_events h1.1; have := occ_self_pos n
      rcases (show occ n (F n) = 2 ∨ occ n (F n) = 1 by omega) with h | h
      · exact Or.inl ⟨h1, h, by omega⟩
      · exact Or.inr ⟨h1, h, by omega⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · have := succ_eq_events h1.1; exact ⟨h1, by omega⟩
      · have := succ_eq_events h1.1; exact ⟨h1, by omega⟩
  · rw [Finset.disjoint_filter]
    intro n _ h1 h2
    unfold Ev at h1 h2; omega

/-- The `(1,0)`-event at `t` is matched if the same value has a `(2,0)`-event before `N`. -/
def Matched (N t : ℕ) : Prop := ∃ n, t < n ∧ n < N ∧ F n = F t ∧ Ev 2 0 n

open Classical in
/-- `U_N`: `(1,0)`-events before `N` whose value has no `(2,0)`-event before `N`. -/
noncomputable def U (N : ℕ) : ℕ := ((Finset.Ico 2 N).filter (fun t => Ev 1 0 t ∧ ¬ Matched N t)).card

lemma E_mono {t n : ℕ} (v : ℕ) (h : t ≤ n) : E t v ≤ E n v := by
  unfold E
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨by omega, hj.2⟩

lemma occ_one_iff_first {t : ℕ} : occ t (F t) = 1 ↔ ∀ j < t, F j ≠ F t := by
  unfold occ
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩ j hj hfj
    have h1 : j ∈ (Finset.range (t + 1)).filter (fun i => F i = F t) := by simp; exact ⟨by omega, hfj⟩
    have h2 : t ∈ (Finset.range (t + 1)).filter (fun i => F i = F t) := by simp
    rw [ha, Finset.mem_singleton] at h1 h2
    omega
  · intro h
    refine ⟨t, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne; exact h j (by omega) h2
    · rintro rfl; exact ⟨by omega, rfl⟩

open Classical in
theorem card20_add_U (N : ℕ) : cnt 2 0 N + U N = cnt 1 0 N := by
  have hsplit : cnt 1 0 N = ((Finset.Ico 2 N).filter (fun t => Ev 1 0 t ∧ Matched N t)).card + U N := by
    unfold cnt U
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_filter]; intro t _ h1 h2; exact h2.2 h1.2
  rw [hsplit]
  congr 1
  unfold cnt
  -- bijection: a (2,0)-event n ↦ the first occurrence of F n
  have hex : ∀ n, ∃ t, F t = F n := fun n => ⟨n, rfl⟩
  apply Finset.card_bij (fun n _ => Nat.find (hex n))
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Ev] at hn
    obtain ⟨⟨hn2, hnN⟩, hocc, hE⟩ := hn
    have ft : F (Nat.find (hex n)) = F n := Nat.find_spec (hex n)
    have hle : Nat.find (hex n) ≤ n := Nat.find_min' (hex n) rfl
    have hfirst : ∀ j < Nat.find (hex n), F j ≠ F (Nat.find (hex n)) := fun j hj h =>
      Nat.find_min (hex n) hj (h.trans ft)
    have hne : Nat.find (hex n) ≠ n := by
      intro heq
      have := occ_one_iff_first.mpr (heq ▸ hfirst)
      omega
    have ht2 : 2 ≤ Nat.find (hex n) := by
      by_contra h
      have hF := two_le_F hn2
      interval_cases (Nat.find (hex n))
      · rw [F_zero] at ft; omega
      · rw [F_one] at ft; omega
    have hE0 : E (Nat.find (hex n)) (F (Nat.find (hex n))) = 0 := by
      have := E_mono (F n) hle
      rw [ft]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht2, by omega⟩,
      ⟨occ_one_iff_first.mpr hfirst, hE0⟩, ⟨n, by omega, hnN, ft.symm, hocc, hE⟩⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ico, Ev] at ha hb
    have fa : F (Nat.find (hex a)) = F a := Nat.find_spec (hex a)
    have fb : F (Nat.find (hex b)) = F b := Nat.find_spec (hex b)
    have hFab : F a = F b := by rw [← fa, ← fb, hab]
    have key : ∀ x y, x < y → F x = F y → occ x (F x) = 2 → occ y (F y) = 2 → False := by
      intro x y hxy hF hx hy
      have h1 := occ_split (F y) hxy.le
      have hmem : y ∈ (Finset.Ico (x + 1) (y + 1)).filter (fun j => F j = F y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      have h2 := Finset.card_pos.mpr ⟨y, hmem⟩
      have h3 : occ x (F y) = 2 := hF ▸ hx
      omega
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key a b h hFab ha.2.1 hb.2.1
    · exact key b a h hFab.symm hb.2.1 ha.2.1
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    rw [Finset.mem_Ico] at ht'
    unfold Matched at ht'
    obtain ⟨⟨ht2, htN⟩, h10, n, htn, hnN, fnt, h20⟩ := ht'
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hnN⟩, h20⟩, ?_⟩
    · have hfirst := occ_one_iff_first.mp h10.1
      have hle : Nat.find (hex n) ≤ t := Nat.find_min' (hex n) fnt.symm
      have ft : F (Nat.find (hex n)) = F n := Nat.find_spec (hex n)
      by_contra hne
      exact hfirst _ (by omega) (ft.trans fnt)

/-- **REPORT 2.11.** `m_N(4) + U_N = m_N(3) + E11_N`, i.e. `m_N(4) - m_N(3) = E11_N - U_N`. -/
theorem identity_four_three (N : ℕ) : occ N 4 + U N = occ N 3 + cnt 1 1 N := by
  rw [occ_four_eq, occ_three_eq, ← card20_add_U N]
  ring

end FactorCounting
