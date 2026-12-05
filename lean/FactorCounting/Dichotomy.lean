import FactorCounting.Basic

/-!
# The dichotomy

* `H2 → Main` (the argument of the merged reduction `mo-376929.R1` with H1, redone for this API);
* `Main → ThreeRecurs → H2`;
* `¬ Tendsto F atTop atTop → H2` (pigeonhole) and `H2 → ¬ Tendsto F atTop atTop`.
Hence: either every positive integer appears, or `F n → ∞` (`dichotomy`), and
`Main ↔ H2 ↔ ThreeRecurs ↔ ¬ Tendsto F atTop atTop`.
-/

namespace FactorCounting

open Filter

/-- Every positive integer appears. -/
def Main : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n, F n = m

/-- Some value occurs infinitely often. -/
def H2 : Prop := ∃ d : ℕ, ∀ N : ℕ, ∃ n > N, F n = d

/-- The value 3 occurs infinitely often. -/
def ThreeRecurs : Prop := ∀ N : ℕ, ∃ n > N, F n = 3

/-- If `d` recurs and, after time `i` (an occurrence of `d`), only `d` itself among the divisors of
`d` occurs, then the counts `D n d` at later occurrences of `d` run through `D i d + k`, all `k`. -/
lemma returns {d i : ℕ} (fi : F i = d) (inf : ∀ N, ∃ n > N, F n = d)
    (stable : ∀ n > i, F n ∣ d → F n = d) (k : ℕ) :
    ∃ n ≥ i, F n = d ∧ D n d = D i d + k := by
  induction k with
  | zero => exact ⟨i, le_rfl, fi, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn, fn, sn⟩ := ih
    classical
    let j := Nat.find (inf n)
    have hj : n < j ∧ F j = d := Nat.find_spec (inf n)
    refine ⟨j, by omega, hj.2, ?_⟩
    rw [D_split d (by omega : n ≤ j), sn]
    have : (Finset.Ico (n + 1) (j + 1)).filter (fun t => F t ∣ d) = {j} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hd⟩
        have ft := stable t (by omega) hd
        have : j ≤ t := Nat.find_min' (inf n) ⟨by omega, ft⟩
        omega
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, hj.2 ▸ dvd_rfl⟩
    rw [this]; simp; omega

lemma cutoff (d : ℕ) (h : ∀ t < d, ¬ ∀ N : ℕ, ∃ n > N, F n = t) :
    ∃ N, ∀ n > N, d ≤ F n := by
  induction d with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨a, ha⟩ := ih (fun t ht => h t (by omega))
    have hd := h d (by omega)
    push Not at hd
    obtain ⟨b, hb⟩ := hd
    exact ⟨max a b, fun n hn => by have := ha n (by omega); have := hb n (by omega); omega⟩

/-- If 3 recurs, every positive integer appears. -/
theorem main_of_threeRecurs (h3 : ThreeRecurs) : Main := by
  intro m hm
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h
  · exact ⟨0, F_zero⟩
  · exact ⟨2, F_two⟩
  · have stable (n : ℕ) (hn : n > 3) (div : F n ∣ 3) : F n = 3 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp div with e | e
      · exact absurd e (F_ne_one (by omega))
      · exact e
    obtain ⟨j, _, fj, sj⟩ := returns (i := 3) (d := 3) F_three h3 stable (m - 3)
    have init : D 3 3 = 3 := by decide
    exact ⟨j + 1, by rw [F_succ, fj, sj, init]; omega⟩

/-- `H2` implies `Main`. -/
theorem main_of_H2 (h : H2) : Main := by
  classical
  apply main_of_threeRecurs
  let d := Nat.find h
  have hd : ∀ N, ∃ n > N, F n = d := Nat.find_spec h
  obtain ⟨N, hN⟩ := cutoff d (fun t ht => Nat.find_min h ht)
  obtain ⟨i, hi, fi⟩ := hd (max N 2)
  have dp : 0 < d := fi ▸ F_pos i
  have tail : ∀ k ≥ D i d, ∃ n, F n = k := by
    intro k hk
    have stable (n : ℕ) (hn : n > i) (div : F n ∣ d) : F n = d :=
      le_antisymm (Nat.le_of_dvd dp div) (hN n (by omega))
    obtain ⟨j, _, fj, sj⟩ := returns fi hd stable (k - D i d)
    exact ⟨j + 1, by rw [F_succ, fj, sj]; omega⟩
  intro M
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (max (D i d) (M + 2))
  have occurs := tail p (by omega)
  let t := Nat.find occurs
  have ft : F t = p := Nat.find_spec occurs
  have bound := F_le t
  exact ⟨t + 1, by omega, new_prime_three prime ft (fun j hj => Nat.find_min occurs hj)⟩

/-- `Main` implies that 3 recurs (each new prime is followed by 3). -/
theorem threeRecurs_of_main (h : Main) : ThreeRecurs := by
  classical
  intro N
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (N + 2)
  have occurs := h p prime.one_lt.le
  let t := Nat.find occurs
  have ft : F t = p := Nat.find_spec occurs
  have bound := F_le t
  exact ⟨t + 1, by omega, new_prime_three prime ft (fun j hj => Nat.find_min occurs hj)⟩

theorem H2_of_threeRecurs (h : ThreeRecurs) : H2 := ⟨3, h⟩

theorem not_tendsto_of_H2 (h : H2) : ¬ Tendsto F atTop atTop := by
  obtain ⟨d, hd⟩ := h
  intro ht
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ht) (d + 1)
  obtain ⟨n, hn, fn⟩ := hd N
  have := hN n hn.le
  omega

theorem H2_of_not_tendsto (h : ¬ Tendsto F atTop atTop) : H2 := by
  rw [tendsto_atTop_atTop] at h
  push Not at h
  obtain ⟨B, hB⟩ := h
  by_contra hH2
  obtain ⟨N, hN⟩ := cutoff B (fun t _ ht => hH2 ⟨t, ht⟩)
  obtain ⟨n, hn, fn⟩ := hB (N + 1)
  have := hN n (by omega)
  omega

/-- **Dichotomy.** Either every positive integer appears, or `F n → ∞`. -/
theorem dichotomy : Main ∨ Tendsto F atTop atTop := by
  by_cases h : Tendsto F atTop atTop
  · exact Or.inr h
  · exact Or.inl (main_of_H2 (H2_of_not_tendsto h))

theorem main_iff_H2 : Main ↔ H2 :=
  ⟨fun h => H2_of_threeRecurs (threeRecurs_of_main h), main_of_H2⟩

theorem main_iff_not_tendsto : Main ↔ ¬ Tendsto F atTop atTop :=
  ⟨fun h => not_tendsto_of_H2 (main_iff_H2.mp h), fun h => main_of_H2 (H2_of_not_tendsto h)⟩

theorem main_iff_threeRecurs : Main ↔ ThreeRecurs :=
  ⟨threeRecurs_of_main, main_of_threeRecurs⟩

end FactorCounting
