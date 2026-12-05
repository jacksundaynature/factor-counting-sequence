import FactorCounting.RW.Gen
import FactorCounting.Sqf.Enum

/-!
# The squarefree-enumeration world (notes/06 §6.4(a), notes/05 §13.2)

`a 0 = 1`, `a (n+1) = #{j ≤ n : e (a j) ∣ e (a n)}` with `e` the squarefree enumeration. This is the relation
world `RW.c sq id` for the reflexive relation `sq x y :⇔ e x ∣ e y` (not contained in `∣`).

* `a_succ`, `a_pos`, `a_one`, `a_two`.
* `a_ne_one`: `a n ≠ 1` for `n ≥ 2` (the two initial 1's are counted, so `a (n+1) ≥ 2`).
* `succ_of_three`: if `a n = 3` (`n ≥ 1`) then `a (n+1) = 2 + #{j ≤ n : a j = 3}`.
* `all_appear_of_three_recurs`: if 3 occurs infinitely often, every positive integer occurs.
* `exists_three_witness`: for `n ≥ 2` there is `j ∈ [2, n]` with `e (a j) ∣ e (a n)` and `a (j+1) = 3`
  (take the least such `j`; at time `j` only the two 1's and `j` itself are counted).
-/

namespace FactorCounting.Sqf

open FactorCounting.RW Finset

/-- The relation of the world. -/
def sq (x y : ℕ) : Prop := e x ∣ e y

noncomputable instance : DecidableRel sq := fun _ _ => Classical.dec _

instance : IsRefl ℕ sq := ⟨fun _ => dvd_rfl⟩

/-- The squarefree-enumeration sequence. -/
noncomputable def a : ℕ → ℕ := RW.c sq id

/-- Its counter: `cnt n x = #{j ≤ n : e (a j) ∣ e x}`. -/
noncomputable def cnt (n x : ℕ) : ℕ := RW.Dg sq id n x

/-- Occurrences: `occ n v = #{j ≤ n : a j = v}`. -/
noncomputable def occ (n v : ℕ) : ℕ := RW.cocc sq id n v

lemma a_zero : a 0 = 1 := rfl

lemma a_succ (n : ℕ) : a (n + 1) = cnt n (a n) := RW.c_succ n

lemma cnt_def (n x : ℕ) : cnt n x = ((range (n + 1)).filter (fun j => sq (a j) x)).card := rfl

lemma occ_def (n v : ℕ) : occ n v = ((range (n + 1)).filter (fun j => a j = v)).card := rfl

lemma a_pos (n : ℕ) : 0 < a n := RW.c_pos n

lemma sq_one_left (y : ℕ) : sq 1 y := by unfold sq; rw [e_one]; exact one_dvd _

lemma eq_one_of_sq_one {x : ℕ} (hx : 1 ≤ x) (h : sq x 1) : x = 1 := by
  unfold sq at h
  rw [e_one, Nat.dvd_one] at h
  exact e_inj hx le_rfl (h.trans e_one.symm)

lemma sq_trans {x y z : ℕ} (h1 : sq x y) (h2 : sq y z) : sq x z := dvd_trans h1 h2

lemma a_one : a 1 = 1 := by
  rw [a_succ, cnt_def, a_zero]
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext j
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨h, -⟩; omega
  · rintro rfl; exact ⟨by omega, by rw [a_zero]; exact sq_one_left _⟩

/-- The counter at `n ≥ 1` counts the times `0, 1` and `n`. -/
lemma two_lt_cnt_self {n : ℕ} (hn : 2 ≤ n) : 3 ≤ cnt n (a n) := by
  rw [cnt_def]
  have hsub : ({0, 1, n} : Finset ℕ) ⊆ (range (n + 1)).filter (fun j => sq (a j) (a n)) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    simp only [mem_filter, mem_range]
    rcases hj with rfl | rfl | rfl
    · exact ⟨by omega, by rw [a_zero]; exact sq_one_left _⟩
    · exact ⟨by omega, by rw [a_one]; exact sq_one_left _⟩
    · exact ⟨by omega, refl_of sq _⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
    card_singleton] at this
  exact this

lemma a_two : a 2 = 2 := by
  rw [a_succ, cnt_def, a_one]
  have : (range 2).filter (fun j => sq (a j) 1) = {0, 1} := by
    ext j
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, -⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, by rw [a_zero]; exact refl_of sq _⟩
      · exact ⟨by omega, by rw [a_one]; exact refl_of sq _⟩
  rw [this]; rfl

lemma three_le_a {n : ℕ} (hn : 3 ≤ n) : 3 ≤ a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ]; exact two_lt_cnt_self (by omega)

lemma a_ne_one {n : ℕ} (hn : 2 ≤ n) : a n ≠ 1 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h
  · rw [a_two]; omega
  · have := three_le_a (n := n) (by omega); omega

lemma a_eq_one_iff (n : ℕ) : a n = 1 ↔ n ≤ 1 := by
  constructor
  · intro h; by_contra hc; exact a_ne_one (by omega) h
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl
    · exact a_zero
    · exact a_one

lemma occ_one {n : ℕ} (hn : 1 ≤ n) : occ n 1 = 2 := by
  rw [occ_def]
  have : (range (n + 1)).filter (fun j => a j = 1) = {0, 1} := by
    ext j
    simp only [mem_filter, mem_range, mem_insert, mem_singleton, a_eq_one_iff]
    omega
  rw [this]; rfl

lemma sq_three {x : ℕ} (hx : 1 ≤ x) (h : sq x 3) : x = 1 ∨ x = 3 := by
  unfold sq at h
  rw [e_three, Nat.dvd_prime Nat.prime_three] at h
  rcases h with h | h
  · exact Or.inl (e_inj hx le_rfl (h.trans e_one.symm))
  · exact Or.inr (e_inj hx (by norm_num) (h.trans e_three.symm))

/-- **Claim (i).** After a 3 comes `2 + (number of 3's so far)`. -/
theorem succ_of_three {n : ℕ} (hn : 1 ≤ n) (h3 : a n = 3) : a (n + 1) = 2 + occ n 3 := by
  rw [a_succ, h3, cnt_def, ← occ_one hn, occ_def, occ_def, ← card_union_of_disjoint]
  · congr 1
    ext j
    simp only [mem_filter, mem_range, mem_union]
    constructor
    · rintro ⟨hj, hs⟩
      rcases sq_three (a_pos j) hs with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, h⟩
    · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
      · exact ⟨hj, h ▸ sq_one_left 3⟩
      · exact ⟨hj, h ▸ refl_of sq 3⟩
  · rw [disjoint_filter]; intro j _ h1 h2; omega

lemma occ_succ (n v : ℕ) : occ (n + 1) v = occ n v + if a (n + 1) = v then 1 else 0 :=
  RW.cocc_succ n v

lemma occ_zero_three : occ 0 3 = 0 := by
  rw [occ_def]; simp [a_zero]

/-- **3 recurs ⇒ every positive integer occurs.** -/
theorem all_appear_of_three_recurs (hinf : ∀ N, ∃ n > N, a n = 3) :
    ∀ k, 1 ≤ k → ∃ n, a n = k := by
  intro k hk
  classical
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · exact ⟨0, a_zero⟩
    · exact ⟨2, a_two⟩
  -- the count of 3's is unbounded
  have hunb : ∀ m, ∃ n, m ≤ occ n 3 := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn', fn'⟩ := hinf n
      refine ⟨n', ?_⟩
      have : occ n 3 < occ n' 3 := by
        rw [occ_def, occ_def]
        have hss : (range (n + 1)).filter (fun j => a j = 3) ⊂ (range (n' + 1)).filter (fun j => a j = 3) := by
          refine ⟨fun j hj => ?_, fun hsub => ?_⟩
          · simp only [mem_filter, mem_range] at hj ⊢; exact ⟨by omega, hj.2⟩
          · have := hsub (show n' ∈ (range (n' + 1)).filter (fun j => a j = 3) by simp [fn'])
            simp only [mem_filter, mem_range] at this; omega
        exact card_lt_card hss
      omega
  have ex : ∃ n, k - 2 ≤ occ n 3 := hunb (k - 2)
  set n := Nat.find ex
  have hn : k - 2 ≤ occ n 3 := Nat.find_spec ex
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, occ_zero_three] at hn; omega
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hprev : occ m 3 < k - 2 := by
      have := Nat.find_min ex (show m < n by omega); omega
    have hstep := occ_succ m 3
    rw [← hm] at hstep
    have hcl : a n = 3 := by
      by_contra hne; rw [if_neg hne] at hstep; omega
    rw [if_pos hcl] at hstep
    exact ⟨n + 1, by rw [succ_of_three (by omega) hcl]; omega⟩

/-- **The witness.** For `n ≥ 2` there is `j ∈ [2, n]` with `e (a j) ∣ e (a n)` and `a (j+1) = 3`. -/
theorem exists_three_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ j, 2 ≤ j ∧ j ≤ n ∧ sq (a j) (a n) ∧ a (j + 1) = 3 := by
  classical
  have ex : ∃ j, 2 ≤ j ∧ j ≤ n ∧ sq (a j) (a n) := ⟨n, hn, le_rfl, refl_of sq _⟩
  set j := Nat.find ex
  obtain ⟨hj2, hjn, hjs⟩ := Nat.find_spec ex
  have hmin : ∀ i, 2 ≤ i → i < j → ¬ sq (a i) (a n) := fun i h2 hlt hs =>
    Nat.find_min ex hlt ⟨h2, by omega, hs⟩
  refine ⟨j, hj2, hjn, hjs, ?_⟩
  rw [a_succ, cnt_def]
  have : (range (j + 1)).filter (fun i => sq (a i) (a j)) = {0, 1, j} := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi, hs⟩
      by_contra hne
      push Not at hne
      exact hmin i (by omega) (by omega) (sq_trans hs hjs)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by rw [a_zero]; exact sq_one_left _⟩
      · exact ⟨by omega, by rw [a_one]; exact sq_one_left _⟩
      · exact ⟨by omega, refl_of sq _⟩
  rw [this, card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
    card_singleton]

end FactorCounting.Sqf
