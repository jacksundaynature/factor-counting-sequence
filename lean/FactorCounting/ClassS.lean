import FactorCounting.Gen
import FactorCounting.ProjSmooth
import FactorCounting.Dichotomy

/-!
# Theorem S (class maps) — statement file (notes/08b_scope.md §0–2)

A **class map** `g : ℕ → ℕ` satisfies, for `m ≥ 1`:
* (C1) `g m ∣ m` and `1 ≤ g m`;
* (C2) every divisor `d` of a class `g m` is itself a class fixed by `g`: `g d = d`.
(So the set of classes is divisor-closed and `g` is the identity on it; in particular `g 1 = 1`.)

The **g-world** is `Gen.c g`: `c 0 = 1`, `c (n+1) = #{ j ≤ n : g (c j) ∣ g (c n) }`.

* `TheoremS`: for every class map some class is visited infinitely often.
* `isClassMap_id`, `main_of_theoremS`: the instance `g = id` is the original sequence, and Theorem S
  for `g = id` gives `Main` (some value recurs ⇒ every positive integer appears).
* `isClassMap_gS`: the `S`-part (`proj_S`) is a class map, for every finite set `S` of primes.
-/

namespace FactorCounting.Gen

/-- Class maps. -/
structure IsClassMap (g : ℕ → ℕ) : Prop where
  dvd : ∀ m, 1 ≤ m → g m ∣ m
  pos : ∀ m, 1 ≤ m → 1 ≤ g m
  closed : ∀ m, 1 ≤ m → ∀ d, d ∣ g m → g d = d

/-- Divisor maps: only (C1), `g m ∣ m` for `m ≥ 1` (positivity follows). -/
structure DivMap (g : ℕ → ℕ) : Prop where
  dvd : ∀ m, 1 ≤ m → g m ∣ m

lemma DivMap.pos {g : ℕ → ℕ} (hg : DivMap g) (m : ℕ) (hm : 1 ≤ m) : 1 ≤ g m := by
  rcases Nat.eq_zero_or_pos (g m) with h | h
  · have := hg.dvd m hm; rw [h, zero_dvd_iff] at this; omega
  · exact h

lemma DivMap.one {g : ℕ → ℕ} (hg : DivMap g) : g 1 = 1 :=
  Nat.eq_one_of_dvd_one (hg.dvd 1 le_rfl)

/-- **Theorem S** for divisor maps (only `g m ∣ m`). -/
def TheoremS1 : Prop :=
  ∀ g : ℕ → ℕ, DivMap g → ∃ s, ∀ N, ∃ n > N, g (c g n) = s

/-- **Theorem S.** -/
def TheoremS : Prop :=
  ∀ g : ℕ → ℕ, IsClassMap g → ∃ s, ∀ N, ∃ n > N, g (c g n) = s

lemma IsClassMap.one {g : ℕ → ℕ} (hg : IsClassMap g) : g 1 = 1 :=
  Nat.eq_one_of_dvd_one (hg.dvd 1 le_rfl)

lemma IsClassMap.toDivMap {g : ℕ → ℕ} (hg : IsClassMap g) : DivMap g := ⟨hg.dvd⟩

lemma theoremS_of_theoremS1 (h : TheoremS1) : TheoremS := fun g hg => h g hg.toDivMap

lemma isClassMap_id : IsClassMap id :=
  ⟨fun _ _ => dvd_rfl, fun _ h => h, fun _ _ _ _ => rfl⟩

/-- Theorem S for `g = id` gives the conjecture. -/
theorem main_of_theoremS (hS : TheoremS) : Main := by
  obtain ⟨s, hs⟩ := hS id isClassMap_id
  apply main_of_H2
  refine ⟨s, fun N => ?_⟩
  obtain ⟨n, hn, h⟩ := hs N
  exact ⟨n, hn, by rw [← h, c_id]; rfl⟩

lemma isClassMap_gS {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : IsClassMap (gS S) := by
  refine ⟨fun m _ => gS_dvd hS m, fun m _ => Nat.pos_of_ne_zero (gS_smooth hS m).1,
    fun m _ d hd => gS_of_smooth (smooth_of_dvd (gS_smooth hS m) hd)⟩

end FactorCounting.Gen
