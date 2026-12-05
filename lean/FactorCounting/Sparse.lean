import FactorCounting.Barrier

/-!
# Late values are locally sparse (notes/03 Prop 2.10, combinatorial core)

* `card_multiples_Ico_le`: an interval of `X` integers contains at most `X / d + 1` multiples of `d ≥ 1`.
* `late_sparse` (unconditional): if every successor after time `T` is `≥ g`, then in any interval
  `[Y, Y + X)` the number of integers that occur as terms after time `T` is at most
  `(∑_{j ≤ T} (X / F j + 1)) / (g - 1)`; i.e. `(g - 1) · #late ≤ ∑_{j ≤ T} (X / F j + 1)`.
-/

namespace FactorCounting

lemma card_multiples_Ico_le (Y X d : ℕ) (hd : 0 < d) :
    ((Finset.Ico Y (Y + X)).filter (fun x => d ∣ x)).card ≤ X / d + 1 := by
  have hmaps : ∀ x ∈ (Finset.Ico Y (Y + X)).filter (fun x => d ∣ x),
      (x - Y) / d ∈ Finset.range (X / d + 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hinj : Set.InjOn (fun x => (x - Y) / d)
      ((Finset.Ico Y (Y + X)).filter (fun x => d ∣ x) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    obtain ⟨⟨ha1, ha2⟩, ⟨ka, rfl⟩⟩ := ha
    obtain ⟨⟨hb1, hb2⟩, ⟨kb, rfl⟩⟩ := hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hk : ka + 1 ≤ kb := by
        by_contra hk; push Not at hk
        have : d * kb ≤ d * ka := Nat.mul_le_mul_left _ (by omega)
        omega
      have h1 : d * ka - Y + d ≤ d * kb - Y := by
        have : d * (ka + 1) ≤ d * kb := Nat.mul_le_mul_left _ hk
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have h2 : (d * ka - Y) / d + 1 ≤ (d * kb - Y) / d := by
        calc (d * ka - Y) / d + 1 = (d * ka - Y + d) / d := by
              rw [Nat.add_div_right _ hd]
          _ ≤ (d * kb - Y) / d := Nat.div_le_div_right h1
      omega
    · have hk : kb + 1 ≤ ka := by
        by_contra hk; push Not at hk
        have : d * ka ≤ d * kb := Nat.mul_le_mul_left _ (by omega)
        omega
      have h1 : d * kb - Y + d ≤ d * ka - Y := by
        have : d * (kb + 1) ≤ d * ka := Nat.mul_le_mul_left _ hk
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have h2 : (d * kb - Y) / d + 1 ≤ (d * ka - Y) / d := by
        calc (d * kb - Y) / d + 1 = (d * kb - Y + d) / d := by
              rw [Nat.add_div_right _ hd]
          _ ≤ (d * ka - Y) / d := Nat.div_le_div_right h1
      omega
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa using this

open Classical in
theorem late_sparse {g T : ℕ} (hT : ∀ s > T, g ≤ F (s + 1)) (Y X : ℕ) :
    (g - 1) * ((Finset.Ico Y (Y + X)).filter (fun x => ∃ t, T < t ∧ F t = x)).card ≤
      ∑ j ∈ Finset.range (T + 1), (X / F j + 1) := by
  classical
  set I := Finset.Ico Y (Y + X)
  set L := I.filter (fun x => ∃ t, T < t ∧ F t = x)
  have h1 : (g - 1) * L.card ≤ ∑ x ∈ L, D T x := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro x hx
    simp only [L, Finset.mem_filter] at hx
    obtain ⟨t, ht, rfl⟩ := hx.2
    have := barrier_general (x := F t) hT ht dvd_rfl
    omega
  have h2 : ∑ x ∈ L, D T x ≤ ∑ x ∈ I, D T x :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : ∑ x ∈ I, D T x = ∑ j ∈ Finset.range (T + 1), (I.filter (fun x => F j ∣ x)).card := by
    unfold D
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h4 : ∑ j ∈ Finset.range (T + 1), (I.filter (fun x => F j ∣ x)).card ≤
      ∑ j ∈ Finset.range (T + 1), (X / F j + 1) :=
    Finset.sum_le_sum fun j _ => card_multiples_Ico_le Y X (F j) (F_pos j)
  omega

end FactorCounting
