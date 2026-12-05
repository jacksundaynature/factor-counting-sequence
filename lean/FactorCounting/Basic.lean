import Mathlib

/-!
# The factor-counting sequence: definitions and the successor formula

Definitions copied from `statements/mo-376929.lean` (Left to Solve, Apache-2.0).
`F 0 = 1`, `F (n+1) = #{ j ≤ n : F j ∣ F n }`.

Main API:
* `occ n d` = number of `j ≤ n` with `F j = d`; `D n x` = number of `j ≤ n` with `F j ∣ x`.
* `F_succ : F (n+1) = D n (F n)`; `D_eq_sum : D n x = ∑ d ∈ x.divisors, occ n d`.
* `D_succ`, `occ_succ` (one-step updates), `F_le`, `two_le_F`, `three_le_F`,
  `occ_one`, `occ_two` (1 occurs twice, 2 once), `occ_add_two_le` (k-th occurrence ↦ successor ≥ k+2).
-/

namespace FactorCounting

/-- The next term after the list `l`. -/
def next (l : List ℕ) : ℕ := l.countP fun x => decide (x ∣ l.getLastD 1)

/-- The first `n + 1` terms. -/
def pre : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pre n ++ [next (pre n)]

/-- The `n`-th term, from `n = 0`. -/
def F (n : ℕ) : ℕ := (pre n).getLastD 1

/-- Number of `j ≤ n` with `F j ∣ x`. -/
def D (n x : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => F j ∣ x)).card

/-- Number of `j ≤ n` with `F j = d`. -/
def occ (n d : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => F j = d)).card

lemma F_succ_next (n : ℕ) : F (n + 1) = next (pre n) := by
  simp [F, pre]

lemma pre_eq_map (n : ℕ) : pre n = (List.range (n + 1)).map F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    simp [pre, F_succ_next]

lemma F_zero : F 0 = 1 := rfl

lemma F_eq_getLast (n : ℕ) : (pre n).getLastD 1 = F n := rfl

lemma countP_range_eq (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (List.range n).countP (fun j => decide (p j)) = ((Finset.range n).filter p).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p n
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [if_neg h]
      simp [h]

/-- The successor formula: `F (n+1)` counts the `j ≤ n` with `F j ∣ F n`. -/
theorem F_succ (n : ℕ) : F (n + 1) = D n (F n) := by
  rw [F_succ_next, next, F_eq_getLast, pre_eq_map, List.countP_map, D]
  exact countP_range_eq (fun j => F j ∣ F n) (n + 1)

lemma D_le (n x : ℕ) : D n x ≤ n + 1 := by
  unfold D
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `F n ≤ n + 1`. -/
theorem F_le (n : ℕ) : F n ≤ n + 1 := by
  cases n with
  | zero => simp [F_zero]
  | succ n => rw [F_succ]; exact (D_le n _).trans (by omega)

lemma F_one : F 1 = 1 := by decide
lemma F_two : F 2 = 2 := by decide
lemma F_three : F 3 = 3 := by decide

/-- Splitting the count at an intermediate time. -/
lemma D_split {a b : ℕ} (x : ℕ) (hab : a ≤ b) :
    D b x = D a x + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => F j ∣ x)).card := by
  unfold D
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma occ_split {a b : ℕ} (d : ℕ) (hab : a ≤ b) :
    occ b d = occ a d + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => F j = d)).card := by
  unfold occ
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma D_succ (n x : ℕ) : D (n + 1) x = D n x + if F (n + 1) ∣ x then 1 else 0 := by
  rw [D_split x (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

lemma occ_succ (n d : ℕ) : occ (n + 1) d = occ n d + if F (n + 1) = d then 1 else 0 := by
  rw [occ_split d (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

lemma D_mono {a b : ℕ} (x : ℕ) (hab : a ≤ b) : D a x ≤ D b x := by
  rw [D_split x hab]; omega

/-- `D` as a sum of occurrence counts over divisors. -/
theorem D_eq_sum (n : ℕ) {x : ℕ} (hx : x ≠ 0) : D n x = ∑ d ∈ x.divisors, occ n d := by
  unfold D occ
  rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := x.divisors)]
  · apply Finset.sum_congr rfl
    intro d hd
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ Nat.dvd_of_mem_divisors hd⟩, h2⟩
  · intro j hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hj
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨hj.2, hx⟩

lemma mem_D {n x j : ℕ} : j ∈ (Finset.range (n + 1)).filter (fun j => F j ∣ x) ↔ j ≤ n ∧ F j ∣ x := by
  simp

lemma F_pos (n : ℕ) : 0 < F n := by
  cases n with
  | zero => simp [F_zero]
  | succ n =>
    rw [F_succ]; unfold D
    exact Finset.card_pos.mpr ⟨n, mem_D.mpr ⟨le_rfl, dvd_rfl⟩⟩

/-- The successor formula in divisor-sum form. -/
theorem F_succ_sum (n : ℕ) : F (n + 1) = ∑ d ∈ (F n).divisors, occ n d := by
  rw [F_succ, D_eq_sum n (F_pos n).ne']

lemma two_le_F {n : ℕ} (hn : 2 ≤ n) : 2 ≤ F n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  rw [F_succ]; unfold D
  have hsub : ({0, 1} : Finset ℕ) ⊆ (Finset.range (k + 1 + 1)).filter (fun j => F j ∣ F (k + 1)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_D.mpr ⟨by omega, by simp [F_zero]⟩
    · exact mem_D.mpr ⟨by omega, by simp [F_one]⟩
  exact (Finset.card_le_card hsub).trans' (by simp)

lemma F_ne_one {n : ℕ} (hn : 2 ≤ n) : F n ≠ 1 := by
  have := two_le_F hn; omega

lemma three_le_F {n : ℕ} (hn : 3 ≤ n) : 3 ≤ F n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 + 1 := ⟨n - 3, by omega⟩
  rw [F_succ]; unfold D
  have hsub : ({0, 1, k + 2} : Finset ℕ) ⊆
      (Finset.range (k + 2 + 1)).filter (fun j => F j ∣ F (k + 2)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact mem_D.mpr ⟨by omega, by simp [F_zero]⟩
    · exact mem_D.mpr ⟨by omega, by simp [F_one]⟩
    · exact mem_D.mpr ⟨le_rfl, dvd_rfl⟩
  refine (Finset.card_le_card hsub).trans' ?_
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)]
  simp

/-- The value `1` occurs exactly twice. -/
lemma occ_one {n : ℕ} (hn : 1 ≤ n) : occ n 1 = 2 := by
  unfold occ
  rw [show (Finset.range (n + 1)).filter (fun j => F j = 1) = {0, 1} by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      by_contra hj
      exact F_ne_one (by omega) h
    · rintro (rfl | rfl)
      · exact ⟨by omega, F_zero⟩
      · exact ⟨by omega, F_one⟩]
  simp

/-- The value `2` occurs exactly once. -/
lemma occ_two {n : ℕ} (hn : 2 ≤ n) : occ n 2 = 1 := by
  unfold occ
  rw [show (Finset.range (n + 1)).filter (fun j => F j = 2) = {2} by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      by_contra hj
      rcases (show j = 0 ∨ j = 1 ∨ 3 ≤ j by omega) with rfl | rfl | h3
      · simp [F_zero] at h
      · simp [F_one] at h
      · have := three_le_F h3; omega
    · rintro rfl
      exact ⟨by omega, F_two⟩]
  simp

/-- For `n ≥ 1`: `F (n+1) = 2 + ∑_{d ∣ F n, d ≠ 1} occ n d`. -/
theorem F_succ_two_add {n : ℕ} (hn : 1 ≤ n) :
    F (n + 1) = 2 + ∑ d ∈ (F n).divisors.erase 1, occ n d := by
  rw [F_succ_sum, ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr (F_pos n).ne'), occ_one hn]

/-- The k-th occurrence (`k = occ n (F n)`) of a value `≥ 2` is followed by a term `≥ k + 2`. -/
theorem occ_add_two_le {n : ℕ} (hn : 2 ≤ n) : occ n (F n) + 2 ≤ F (n + 1) := by
  rw [F_succ_two_add (by omega)]
  have hmem : F n ∈ (F n).divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨F_ne_one hn, Nat.mem_divisors_self _ (F_pos n).ne'⟩
  have := Finset.single_le_sum (f := fun d => occ n d) (fun _ _ => Nat.zero_le _) hmem
  omega

/-- Difference of the successors of two occurrences of the same value. -/
theorem succ_diff {a b v : ℕ} (hab : a ≤ b) (ha : F a = v) (hb : F b = v) :
    F (b + 1) = F (a + 1) + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => F j ∣ v)).card := by
  rw [F_succ, F_succ, ha, hb, D_split v hab]

/-- Successors of distinct occurrences of a value strictly increase. -/
theorem succ_lt_succ {a b v : ℕ} (hab : a < b) (ha : F a = v) (hb : F b = v) :
    F (a + 1) < F (b + 1) := by
  rw [succ_diff hab.le ha hb]
  have : b ∈ (Finset.Ico (a + 1) (b + 1)).filter (fun j => F j ∣ v) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hab, by omega⟩, hb ▸ dvd_rfl⟩
  have := Finset.card_pos.mpr ⟨b, this⟩
  omega

/-- **Freeze lemma.** If no proper divisor of `v` occurs at times in `(a, b]`, then between two
occurrences `a ≤ b` of `v` the successor grows exactly by the number of new occurrences of `v`. -/
theorem freeze {a b v : ℕ} (hab : a ≤ b) (ha : F a = v) (hb : F b = v)
    (hfree : ∀ j, a < j → j ≤ b → F j ∣ v → F j = v) :
    F (b + 1) + occ a v = F (a + 1) + occ b v := by
  rw [succ_diff hab ha hb, occ_split v hab]
  have : (Finset.Ico (a + 1) (b + 1)).filter (fun j => F j ∣ v) =
      (Finset.Ico (a + 1) (b + 1)).filter (fun j => F j = v) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hfree j (by omega) (by omega) h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ dvd_rfl⟩
  rw [this]; omega

/-- A first occurrence (time `t ≥ 2`) of a value none of whose divisors `> 1` occurred before is
followed by `3`. (Generalises "a new prime is followed by 3".) -/
theorem first_primitive_three {t w : ℕ} (ht : 2 ≤ t) (hw : F t = w)
    (hnew : ∀ j < t, F j ∣ w → F j = 1) : F (t + 1) = 3 := by
  rw [F_succ, hw]; unfold D
  rw [show (Finset.range (t + 1)).filter (fun j => F j ∣ w) = {0, 1, t} by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hd⟩
      by_contra hne
      have hlt : j < t := by omega
      exact F_ne_one (n := j) (by omega) (hnew j hlt hd)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by simp [F_zero]⟩
      · exact ⟨by omega, by simp [F_one]⟩
      · exact ⟨by omega, hw ▸ dvd_rfl⟩]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega)]
  simp

/-- A new prime is followed by `3`. -/
theorem new_prime_three {t p : ℕ} (hp : p.Prime) (hw : F t = p) (hnew : ∀ j < t, F j ≠ p) :
    F (t + 1) = 3 := by
  have ht : 2 ≤ t := by
    by_contra h
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rw [F_zero] at hw; exact hp.one_lt.ne' hw.symm
    · rw [F_one] at hw; exact hp.one_lt.ne' hw.symm
  refine first_primitive_three ht hw fun j hj hd => ?_
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact h
  · exact absurd h (hnew j hj)

end FactorCounting
