import FactorCounting.ProjSmooth

/-!
# proj_S: renewal (notes/05 Thm 3.3 (i))

If some class recurs in proj_S, then class 1 recurs (hence every positive integer occurs).
* `class_returns`: after the proper subclasses of a class `s` have stopped, the counter of `s`
  at the occurrences of `s` runs through every value `Dg i s + k`.
* `classOne_of_class_recurs`.
-/

namespace FactorCounting.Gen

variable {g : ℕ → ℕ}

lemma class_returns {s i : ℕ} (fi : g (c g i) = s) (inf : ∀ N, ∃ n > N, g (c g n) = s)
    (stable : ∀ n > i, g (c g n) ∣ s → g (c g n) = s) (k : ℕ) :
    ∃ n ≥ i, g (c g n) = s ∧ Dg g n s = Dg g i s + k := by
  induction k with
  | zero => exact ⟨i, le_rfl, fi, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn, fn, sn⟩ := ih
    classical
    let j := Nat.find (inf n)
    have hj : n < j ∧ g (c g j) = s := Nat.find_spec (inf n)
    refine ⟨j, by omega, hj.2, ?_⟩
    rw [Dg_split s (by omega : n ≤ j), sn]
    have : (Finset.Ico (n + 1) (j + 1)).filter (fun t => g (c g t) ∣ s) = {j} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hd⟩
        have ft := stable t (by omega) hd
        have : j ≤ t := Nat.find_min' (inf n) ⟨by omega, ft⟩
        omega
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, hj.2 ▸ dvd_rfl⟩
    rw [this]; simp; omega

/-- Finitely many classes that each occur finitely often all stop after some time. -/
lemma eventually_avoid_set (D : Finset ℕ) (h : ∀ d ∈ D, ∃ N, ∀ n > N, g (c g n) ≠ d) :
    ∃ N, ∀ n > N, g (c g n) ∉ D := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => Finset.notMem_empty _⟩
  | insert d D hd ih =>
    obtain ⟨N1, h1⟩ := ih (fun e he => h e (Finset.mem_insert_of_mem he))
    obtain ⟨N2, h2⟩ := h d (Finset.mem_insert_self _ _)
    refine ⟨max N1 N2, fun n hn hmem => ?_⟩
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact h2 n (by omega) h'
    · exact h1 n (by omega) h'

theorem classOne_of_class_recurs {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hrec : ∃ s, ∀ N, ∃ n > N, gS S (c (gS S) n) = s) :
    ∀ N, ∃ n > N, gS S (c (gS S) n) = 1 := by
  classical
  set s := Nat.find hrec
  have hs : ∀ N, ∃ n > N, gS S (c (gS S) n) = s := Nat.find_spec hrec
  -- proper divisors of s do not recur
  have hdiv : ∀ d ∈ s.divisors.filter (· < s), ∃ N, ∀ n > N, gS S (c (gS S) n) ≠ d := by
    intro d hd
    have hlt : d < s := (Finset.mem_filter.mp hd).2
    have := Nat.find_min hrec hlt
    push Not at this
    exact this
  obtain ⟨T0, hT0⟩ := eventually_avoid_set _ hdiv
  obtain ⟨i, hi, fi⟩ := hs T0
  have hspos : 0 < s := by
    rw [← fi]; exact Nat.pos_of_ne_zero (gS_smooth hS _).1
  have stable : ∀ n > i, gS S (c (gS S) n) ∣ s → gS S (c (gS S) n) = s := by
    intro n hn hd
    by_contra hne
    have hle : gS S (c (gS S) n) ≤ s := Nat.le_of_dvd hspos hd
    exact hT0 n (by omega) (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd, hspos.ne'⟩, lt_of_le_of_ne hle hne⟩)
  -- every integer y ≥ Dg i s occurs as a successor
  have tail : ∀ y ≥ Dg (gS S) i s, ∃ n, c (gS S) (n + 1) = y := by
    intro y hy
    obtain ⟨n, _, fn, sn⟩ := class_returns fi hs stable (y - Dg (gS S) i s)
    exact ⟨n, by rw [c_succ, fn, sn]; omega⟩
  intro N
  set R := ∏ p ∈ S, p
  set y := R * (N + Dg (gS S) i s + 1) + 1
  have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero)
  have hyv : y = R * (N + Dg (gS S) i s + 1) + 1 := rfl
  have hRx : N + Dg (gS S) i s + 1 ≤ R * (N + Dg (gS S) i s + 1) := Nat.le_mul_of_pos_left _ hR
  have hy : Dg (gS S) i s ≤ y := by omega
  obtain ⟨n, hn⟩ := tail y hy
  have hcop : R.Coprime y :=
    (Nat.coprime_mul_left_add_right R 1 _).mpr (Nat.coprime_one_right R)
  have hle := c_le (g := gS S) (n + 1)
  refine ⟨n + 1, ?_, by rw [hn]; exact gS_eq_one_of_coprime hS hcop⟩
  omega

end FactorCounting.Gen
