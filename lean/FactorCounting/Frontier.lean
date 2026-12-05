import FactorCounting.Basic

/-!
# The frontier lemma (an internal report 2.10)

* `Xf n` = least positive integer not among `F 0, …, F (n-1)`.
* `lt_Xf_occurs`: every `1 ≤ e < Xf n` occurs before time `n`.
* `first_occ_ge_Xf`: a first occurrence `w = F n` satisfies `Xf n ≤ w`.
* `frontier`: for every `n ≥ 2`, `F (n+1) ≥ 3 + #{e ∣ F n : 1 < e < min(F n, Xf n)}`.
* `frontier_first`: REPORT 2.10 (first occurrence: also `F n ≥ Xf n`).
-/

namespace FactorCounting

lemma exists_missing (n : ℕ) : ∃ m, 1 ≤ m ∧ ∀ j < n, F j ≠ m :=
  ⟨n + 1, by omega, fun j hj h => by have := F_le j; omega⟩

open Classical in
/-- First missing positive integer among `F 0, …, F (n-1)`. -/
noncomputable def Xf (n : ℕ) : ℕ := Nat.find (exists_missing n)

lemma Xf_spec (n : ℕ) : 1 ≤ Xf n ∧ ∀ j < n, F j ≠ Xf n := by
  classical exact Nat.find_spec (exists_missing n)

lemma lt_Xf_occurs {n e : ℕ} (he1 : 1 ≤ e) (he : e < Xf n) : ∃ j < n, F j = e := by
  classical
  have := Nat.find_min (exists_missing n) he
  push Not at this
  exact this he1

lemma first_occ_ge_Xf {n : ℕ} (hnew : ∀ j < n, F j ≠ F n) : Xf n ≤ F n := by
  classical
  by_contra h
  push Not at h
  obtain ⟨j, hj, fj⟩ := lt_Xf_occurs (F_pos n) h
  exact hnew j hj fj

lemma occ_pos_of_lt_Xf {n e : ℕ} (he1 : 1 ≤ e) (he : e < Xf n) : 1 ≤ occ n e := by
  obtain ⟨j, hj, fj⟩ := lt_Xf_occurs he1 he
  unfold occ
  exact Finset.card_pos.mpr ⟨j, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, fj⟩⟩

/-- **Frontier lemma** (count part; holds at every time `n ≥ 2`, not only at first occurrences). -/
theorem frontier {n : ℕ} (hn : 2 ≤ n) :
    3 + ((F n).divisors.filter (fun e => 1 < e ∧ e < F n ∧ e < Xf n)).card ≤ F (n + 1) := by
  set w := F n
  have hw0 : w ≠ 0 := (F_pos n).ne'
  have hw2 : 2 ≤ w := two_le_F hn
  set A := w.divisors.filter (fun e => 1 < e ∧ e < w ∧ e < Xf n)
  have hsub : insert 1 (insert w A) ⊆ w.divisors := by
    intro e he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · exact Nat.one_mem_divisors.mpr hw0
    · exact Nat.mem_divisors_self _ hw0
    · exact (Finset.mem_filter.mp he).1
  have h1A : 1 ∉ insert w A := by
    simp only [Finset.mem_insert, A, Finset.mem_filter]; omega
  have hwA : w ∉ A := by simp only [A, Finset.mem_filter]; omega
  rw [F_succ_sum]
  calc 3 + A.card ≤ occ n 1 + (occ n w + ∑ e ∈ A, occ n e) := by
        have h1 : occ n 1 = 2 := occ_one (by omega)
        have h2 : 1 ≤ occ n w := by
          unfold occ
          exact Finset.card_pos.mpr ⟨n, by simp [w]⟩
        have h3 : A.card ≤ ∑ e ∈ A, occ n e := by
          rw [Finset.card_eq_sum_ones]
          apply Finset.sum_le_sum
          intro e he
          simp only [A, Finset.mem_filter] at he
          exact occ_pos_of_lt_Xf (by omega) he.2.2.2
        omega
    _ = ∑ e ∈ insert 1 (insert w A), occ n e := by
        rw [Finset.sum_insert h1A, Finset.sum_insert hwA]
    _ ≤ ∑ e ∈ w.divisors, occ n e := Finset.sum_le_sum_of_subset hsub

/-- **Frontier lemma (REPORT 2.10).** A first occurrence `w = F n` (`n ≥ 2`) satisfies `w ≥ Xf n` and
`F (n+1) ≥ 3 + #{e ∣ w : 1 < e < min(w, Xf n)}`. -/
theorem frontier_first {n : ℕ} (hn : 2 ≤ n) (hnew : ∀ j < n, F j ≠ F n) :
    Xf n ≤ F n ∧
    3 + ((F n).divisors.filter (fun e => 1 < e ∧ e < F n ∧ e < Xf n)).card ≤ F (n + 1) :=
  ⟨first_occ_ge_Xf hnew, frontier hn⟩

end FactorCounting
