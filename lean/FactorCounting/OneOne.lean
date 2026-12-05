import FactorCounting.Events
import FactorCounting.Frontier

/-!
# Characterisation of `(1,1)`-events (an internal report 2.12)

Let `w = F n` (`n ≥ 2`) with exactly one occurrence up to `n` of a proper divisor `> 1`
(`E n w = 1`; a `(1,1)`-event is the case where `n` is moreover a first occurrence, which is not
needed). Then (`one_one_char`):
* there is a unique proper divisor `d > 1` of `w` that has been seen; `occ n d = 1`, and every other
  proper divisor `e > 1` of `w` has `occ n e = 0`, hence `e ≥ Xf n`;
* the first occurrence of `d` was a `(1,0)`-event;
* `w = d^2` or `w ≥ 2 · Xf n`;
* if `d = 2` and `n ≥ 5`, then `w = 4` or `w / 2` is odd.
-/

namespace FactorCounting

lemma occ_le_E {n w e : ℕ} (he : e ∣ w) (he1 : e ≠ 1) (hew : e ≠ w) : occ n e ≤ E n w := by
  unfold occ E
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨hj.1, hj.2 ▸ he, hj.2 ▸ hew, hj.2 ▸ he1⟩

lemma occ_add_occ_le_E {n w e₁ e₂ : ℕ} (h₁ : e₁ ∣ w) (h₁1 : e₁ ≠ 1) (h₁w : e₁ ≠ w)
    (h₂ : e₂ ∣ w) (h₂1 : e₂ ≠ 1) (h₂w : e₂ ≠ w) (hne : e₁ ≠ e₂) :
    occ n e₁ + occ n e₂ ≤ E n w := by
  unfold occ E
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hj ⊢
    rcases hj with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨h, h₁, h₁w, h₁1⟩
    · exact ⟨h, h₂, h₂w, h₂1⟩
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact hne (h1.symm.trans h2)

lemma Xf_le_of_occ_zero {n e : ℕ} (he : 1 ≤ e) (h0 : occ n e = 0) : Xf n ≤ e := by
  by_contra h
  push Not at h
  have := occ_pos_of_lt_Xf (n := n) he h
  have h2 : occ n e ≤ occ n e := le_refl _
  -- occ n e ≥ 1 contradicts h0
  omega

theorem one_one_char {n : ℕ} (hn : 2 ≤ n) (hE : E n (F n) = 1) :
    ∃ d, d ∣ F n ∧ 1 < d ∧ d < F n ∧ occ n d = 1 ∧
      (∀ e, e ∣ F n → 1 < e → e < F n → e ≠ d → occ n e = 0 ∧ Xf n ≤ e) ∧
      (∃ t, F t = d ∧ (∀ j < t, F j ≠ d) ∧ Ev 1 0 t) ∧
      (F n = d ^ 2 ∨ 2 * Xf n ≤ F n) ∧
      (d = 2 → 5 ≤ n → F n = 4 ∨ ¬ 2 ∣ F n / 2) := by
  classical
  set w := F n with hw
  have hw2 : 2 ≤ w := two_le_F hn
  -- the unique seen proper divisor
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hE
  have hj0mem : j0 ∈ (Finset.range (n + 1)).filter (fun j => F j ∣ w ∧ F j ≠ w ∧ F j ≠ 1) := by
    rw [hj0]; exact Finset.mem_singleton_self _
  simp only [Finset.mem_filter, Finset.mem_range] at hj0mem
  obtain ⟨hj0n, hdw, hdne, hd1⟩ := hj0mem
  set d := F j0
  have hd0 : 0 < d := F_pos j0
  have hdlt : d < w := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdw) hdne
  have hd2 : 2 ≤ d := by omega
  have hdocc : occ n d = 1 := by
    have h1 := occ_le_E (n := n) hdw hd1 hdne
    have h2 : 1 ≤ occ n d := by
      unfold occ; exact Finset.card_pos.mpr ⟨j0, by simp; omega⟩
    omega
  have hother : ∀ e, e ∣ w → 1 < e → e < w → e ≠ d → occ n e = 0 ∧ Xf n ≤ e := by
    intro e he he1 hew hed
    have := occ_add_occ_le_E (n := n) he (by omega) (by omega) hdw hd1 hdne hed
    have h0 : occ n e = 0 := by omega
    exact ⟨h0, Xf_le_of_occ_zero (by omega) h0⟩
  refine ⟨d, hdw, by omega, hdlt, hdocc, hother, ?_, ?_, ?_⟩
  · -- first occurrence of d is a (1,0)-event
    have ex : ∃ t, F t = d := ⟨j0, rfl⟩
    set t := Nat.find ex
    have ft : F t = d := Nat.find_spec ex
    have hfirst : ∀ j < t, F j ≠ d := fun j hj => Nat.find_min ex hj
    have htj0 : t ≤ j0 := Nat.find_min' ex rfl
    refine ⟨t, ft, hfirst, occ_one_iff_first.mpr (fun j hj h => hfirst j hj (h.trans ft)), ?_⟩
    unfold E
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj ⟨hjd, hjne, hj1⟩
    rw [Finset.mem_range] at hj
    rw [ft] at hjd hjne
    have hFj0 : 0 < F j := F_pos j
    have hlt : F j < d := lt_of_le_of_ne (Nat.le_of_dvd hd0 hjd) hjne
    obtain ⟨h0, -⟩ := hother (F j) (hjd.trans hdw) (by omega) (by omega) (by omega)
    have : 1 ≤ occ n (F j) := by
      unfold occ; exact Finset.card_pos.mpr ⟨j, by simp; omega⟩
    omega
  · -- w = d^2 or w ≥ 2 Xf n
    obtain ⟨u, hu⟩ := hdw
    have hu2 : 2 ≤ u := by
      rcases Nat.lt_or_ge u 2 with h | h
      · interval_cases u <;> simp at hu <;> omega
      · exact h
    have huw : u < w := by rw [hu]; nlinarith [hd2, hu2]
    set p := u.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpu : p ∣ u := Nat.minFac_dvd u
    have hpw : p ∣ w := hu ▸ Dvd.dvd.mul_left hpu d
    have hple : p ≤ u := Nat.minFac_le (by omega)
    by_cases hpd : p = d
    · by_cases hud : u = d
      · left; rw [hu, hud, sq]
      · right
        have hdu : d ∣ u := hpd ▸ hpu
        obtain ⟨u', hu'⟩ := hdu
        have hu'2 : 2 ≤ u' := by
          rcases Nat.lt_or_ge u' 2 with h | h
          · interval_cases u'
            · simp at hu'; omega
            · simp at hu'; exact absurd hu' hud
          · exact h
        have hdd : d * d ∣ w := ⟨u', by rw [hu, hu']; ring⟩
        have hddw : d * d < w := by rw [hu, hu']; nlinarith [hd2, hu'2]
        obtain ⟨-, hX⟩ := hother (d * d) hdd (by nlinarith [hd2]) hddw (by nlinarith [hd2])
        have : 2 * (d * d) ≤ w := by rw [hu, hu']; nlinarith [hd2, hu'2]
        omega
    · right
      obtain ⟨-, hX⟩ := hother p hpw hp.one_lt (by omega) hpd
      have : 2 * p ≤ w := by rw [hu]; nlinarith [hd2, hple]
      omega
  · -- d = 2
    intro hd2 hn5
    by_cases h4 : w = 4
    · exact Or.inl h4
    · right
      intro h2
      have h4w : 4 ∣ w := by
        have : w = 2 * (w / 2) := by
          have : 2 ∣ w := by rw [← hd2]; exact hdw
          omega
        obtain ⟨k, hk⟩ := h2
        exact ⟨k, by omega⟩
      have h4lt : 4 < w := lt_of_le_of_ne (Nat.le_of_dvd (by omega) h4w) (Ne.symm h4)
      obtain ⟨h0, -⟩ := hother 4 h4w (by norm_num) h4lt (by omega)
      have : 1 ≤ occ n 4 := by
        unfold occ
        exact Finset.card_pos.mpr ⟨5, by simp; refine ⟨by omega, by decide⟩⟩
      omega

end FactorCounting
