import FactorCounting.Basic

/-!
# Many distinct values (unconditional)

* `pair_injective`: the pairs `(F n, F (n+1))` are pairwise distinct.
* `distinct_values_sq`: among `F 0, …, F N` there are at least `√N` distinct values:
  `N ≤ (#{F 0, …, F N})^2`.
-/

namespace FactorCounting

theorem pair_injective : Function.Injective (fun n => (F n, F (n + 1))) := by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := succ_lt_succ h rfl h1.symm; omega
  · have := succ_lt_succ h rfl h1; omega

theorem distinct_values_sq (N : ℕ) : N ≤ ((Finset.range (N + 1)).image F).card ^ 2 := by
  set V := (Finset.range (N + 1)).image F
  have hmaps : ∀ n ∈ Finset.range N, (F n, F (n + 1)) ∈ V ×ˢ V := by
    intro n hn
    rw [Finset.mem_range] at hn
    simp only [Finset.mem_product, V, Finset.mem_image, Finset.mem_range]
    exact ⟨⟨n, by omega, rfl⟩, ⟨n + 1, by omega, rfl⟩⟩
  have := Finset.card_le_card_of_injOn (fun n => (F n, F (n + 1))) hmaps
    (fun a _ b _ h => pair_injective h)
  rw [Finset.card_range, Finset.card_product] at this
  rw [sq]; exact this

end FactorCounting
