import FactorCounting.Runs

/-!
# Frozen successors are bounded by earlier times (notes/03 Prop 2.9, generic form)

* `frozen_succ_le`: under NOT-H2 there is `P` such that if no proper divisor of `v` occurs after
  time `T ≥ 1`, then every successor of `v` after `T` is `≤ D T v + P - 1` (hence `≤ T + P`).
* `low_succ_le`: if all terms after `T` are `≥ m` and `v < 2m`, every successor of an occurrence of
  `v` after `T` is `≤ T + P`. With `T = τ_{i-1}`, `m = m_i`, `v = m_i`, `b = τ_i` this is
  `m_{i+1} ≤ F(τ_i + 1) ≤ τ_{i-1} + P`.
-/

namespace FactorCounting

theorem frozen_succ_le (h : NotH2) : ∃ P, 2 ≤ P ∧ ∀ T v b, 1 ≤ T → T < b → F b = v →
    (∀ j, T < j → F j ∣ v → F j = v) → F (b + 1) + 1 ≤ D T v + P := by
  obtain ⟨P, hP2, hP⟩ := run_bound h
  refine ⟨P, hP2, fun T v b hT hTb hb hfree => ?_⟩
  classical
  have ex : ∃ a, T < a ∧ F a = v := ⟨b, hTb, hb⟩
  set a := Nat.find ex
  have ha : T < a ∧ F a = v := Nat.find_spec ex
  have hab : a ≤ b := Nat.find_min' ex ⟨hTb, hb⟩
  -- D a v = D T v + 1
  have hDa : D a v = D T v + 1 := by
    rw [D_split v ha.1.le]
    congr 1
    rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hjv := hfree j (by omega) h3
      by_contra hne
      have : a ≤ j := Nat.find_min' ex ⟨by omega, hjv⟩
      omega
    · rintro rfl; exact ⟨⟨by omega, by omega⟩, ha.2 ▸ dvd_rfl⟩
  have hrun := hP a b v (by omega) hab ha.2 hb (fun j h1 h2 h3 => hfree j (by omega) h3)
  rw [F_succ a, ha.2, hDa] at hrun
  omega

theorem low_succ_le (h : NotH2) : ∃ P, 2 ≤ P ∧ ∀ T m v b, 1 ≤ T → T < b → F b = v →
    (∀ j, T < j → m ≤ F j) → v < 2 * m → F (b + 1) ≤ T + P := by
  obtain ⟨P, hP2, hP⟩ := frozen_succ_le h
  refine ⟨P, hP2, fun T m v b hT hTb hb hlow hv => ?_⟩
  have hfree : ∀ j, T < j → F j ∣ v → F j = v := by
    intro j hj hd
    by_contra hne
    have hv0 : 0 < v := hb ▸ F_pos b
    obtain ⟨k, hk⟩ := hd
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hk' | hk'
      · interval_cases k
        · simp at hk; omega
        · simp at hk; exact absurd hk.symm hne
      · exact hk'
    have : 2 * F j ≤ v := by rw [hk, mul_comm]; exact Nat.mul_le_mul_left _ hk2
    have := hlow j hj
    omega
  have h1 := hP T v b hT hTb hb hfree
  have h2 := D_le T v
  omega

end FactorCounting
