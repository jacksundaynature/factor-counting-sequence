import FactorCounting.Basic

/-!
# The heap-ancestor tree world (notes/05 §7, §11)

`x` is an ancestor-or-equal of `y` (`anc x y`) iff `x = ⌊y / 2^j⌋` for some `j ≥ 0`.
`T 0 = 1`, `T (n+1) = #{ j ≤ n : anc (T j) (T n) }` (the count includes `j = n`).
This is the world `tree` of `compute/variants/var.c` (`for (y = x; y; y >>= 1) s += occ[y]`).

API: `anc_iff`, `anc_self`, `anc_half`, `anc_of_anc_half`, `anc_le`, `anc_div_pow`;
`cnt n y = #{j ≤ n : anc (T j) y}`, `tocc n v = #{j ≤ n : T j = v}`;
`T_succ : T (n+1) = cnt n (T n)`, `cnt_split`, `tocc_split`, `T_pos`, `T_le`,
`T_succ_lt` (successors of two occurrences of a value strictly increase), `T_pair_injective`.
-/

namespace FactorCounting.Tree

/-- `x` is an ancestor-or-equal of `y` in the binary heap: `x = y / 2^j` for some `j` (`j ≤ y` suffices). -/
def anc (x y : ℕ) : Prop := ∃ j ∈ Finset.range (y + 1), x = y / 2 ^ j

instance (x y : ℕ) : Decidable (anc x y) := by unfold anc; infer_instance

lemma div_two_pow_self (y : ℕ) : y / 2 ^ y = 0 :=
  Nat.div_eq_of_lt (Nat.lt_two_pow_self)

lemma anc_iff {x y : ℕ} : anc x y ↔ ∃ j, x = y / 2 ^ j := by
  constructor
  · rintro ⟨j, -, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j ≤ y
    · exact ⟨j, Finset.mem_range.mpr (by omega), h⟩
    · refine ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
      rw [h, div_two_pow_self]
      apply Nat.div_eq_of_lt
      calc y < 2 ^ y := Nat.lt_two_pow_self
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma anc_self (y : ℕ) : anc y y := anc_iff.mpr ⟨0, by simp⟩

lemma anc_div_pow (y e : ℕ) : anc (y / 2 ^ e) y := anc_iff.mpr ⟨e, rfl⟩

lemma anc_half (y : ℕ) : anc (y / 2) y := anc_iff.mpr ⟨1, by simp⟩

lemma anc_of_anc_half {x y : ℕ} (h : anc x (y / 2)) : anc x y := by
  obtain ⟨j, hj⟩ := anc_iff.mp h
  exact anc_iff.mpr ⟨j + 1, by rw [hj, Nat.div_div_eq_div_mul, pow_succ, mul_comm]⟩

lemma anc_le {x y : ℕ} (h : anc x y) : x ≤ y := by
  obtain ⟨j, hj⟩ := anc_iff.mp h
  rw [hj]; exact Nat.div_le_self _ _

/-- The next term after the list `l`. -/
def nextT (l : List ℕ) : ℕ := l.countP fun x => decide (anc x (l.getLastD 1))

/-- The first `n + 1` terms. -/
def preT : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => preT n ++ [nextT (preT n)]

/-- The `n`-th term. -/
def T (n : ℕ) : ℕ := (preT n).getLastD 1

/-- Ancestor counter. -/
def cnt (n y : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => anc (T j) y)).card

/-- Occurrences. -/
def tocc (n v : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => T j = v)).card

lemma T_succ_next (n : ℕ) : T (n + 1) = nextT (preT n) := by simp [T, preT]

lemma preT_eq_map (n : ℕ) : preT n = (List.range (n + 1)).map T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    simp [preT, T_succ_next]

lemma T_zero : T 0 = 1 := rfl

theorem T_succ (n : ℕ) : T (n + 1) = cnt n (T n) := by
  rw [T_succ_next, nextT, show (preT n).getLastD 1 = T n from rfl, preT_eq_map, List.countP_map, cnt]
  exact countP_range_eq (fun j => anc (T j) (T n)) (n + 1)

lemma cnt_le (n y : ℕ) : cnt n y ≤ n + 1 := by
  unfold cnt; exact (Finset.card_filter_le _ _).trans (by simp)

theorem T_le (n : ℕ) : T n ≤ n + 1 := by
  cases n with
  | zero => simp [T_zero]
  | succ n => rw [T_succ]; exact (cnt_le n _).trans (by omega)

theorem T_pos (n : ℕ) : 0 < T n := by
  cases n with
  | zero => simp [T_zero]
  | succ n =>
    rw [T_succ]; unfold cnt
    exact Finset.card_pos.mpr ⟨n, by simp [anc_self]⟩

lemma cnt_split {a b : ℕ} (y : ℕ) (hab : a ≤ b) :
    cnt b y = cnt a y + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => anc (T j) y)).card := by
  unfold cnt
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma tocc_split {a b : ℕ} (v : ℕ) (hab : a ≤ b) :
    tocc b v = tocc a v + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => T j = v)).card := by
  unfold tocc
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma cnt_mono {a b : ℕ} (y : ℕ) (hab : a ≤ b) : cnt a y ≤ cnt b y := by
  rw [cnt_split y hab]; omega

/-- Successors of two occurrences of the same value strictly increase. -/
theorem T_succ_lt {a b : ℕ} (hab : a < b) (h : T a = T b) : T (a + 1) < T (b + 1) := by
  rw [T_succ, T_succ, h, cnt_split (T b) hab.le]
  have : b ∈ (Finset.Ico (a + 1) (b + 1)).filter (fun j => anc (T j) (T b)) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hab, by omega⟩, anc_self _⟩
  have := Finset.card_pos.mpr ⟨b, this⟩
  omega

/-- Pair injectivity. -/
theorem T_pair_injective : Function.Injective (fun n => (T n, T (n + 1))) := by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := T_succ_lt h hab.1; omega
  · have := T_succ_lt h hab.1.symm; omega

/-- The first terms agree with `compute/variants/var.c` (world `tree`). -/
theorem prefix24 : preT 23 = [1,1,2,3,3,4,4,5,4,6,5,5,6,6,7,5,7,6,8,7,7,8,8,9] := by decide

end FactorCounting.Tree

open FactorCounting.Tree in
#eval (preT 199 == [1,1,2,3,3,4,4,5,4,6,5,5,6,6,7,5,7,6,8,7,7,8,8,9,7,9,8,10,8,11,8,12,9,9,10,9,11,9,12,10,10,11,10,12,11,11,12,12,13,9,13,10,13,11,13,12,14,10,14,11,14,12,15,10,15,11,15,12,16,13,13,14,13,15,13,16,14,14,15,14,16,15,15,16,16,17,13,17,14,17,15,17,16,18,14,18,15,18,16,19,14,19,15,19,16,20,16,21,16,22,16,23,16,24,17,17,18,17,19,17,20,17,21,17,22,17,23,17,24,18,18,19,18,20,18,21,18,22,18,23,18,24,19,19,20,19,21,19,22,19,23,19,24,20,20,21,20,22,20,23,20,24,21,21,22,21,23,21,24,22,22,23,22,24,23,23,24,24,25,17,25,18,25,19,25,20,25,21,25,22,25,23,25,24,26,18,26,19,26,20])
