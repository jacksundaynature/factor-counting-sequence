import FactorCounting.Basic

/-!
# Class-map generalisation

For an arbitrary "class map" `g : ℕ → ℕ` define
`c g 0 = 1`, `c g (n+1) = #{ j ≤ n : g (c g j) ∣ g (c g n) }`.
The original sequence is the instance `g = id` (`c_id : c id = F`); the projected sequences
`proj_S` are the instances `g = S-smooth part` (`ProjS.lean`).

Generic API (no hypothesis on `g`):
* `cocc g n d` = #{j ≤ n : g (c g j) = d} (class occurrences), `Dg g n x` = #{j ≤ n : g (c g j) ∣ x}.
* `c_succ : c g (n+1) = Dg g n (g (c g n))`, `Dg_eq_sum` (sum over divisors of class counts),
  `Dg_split`, `Dg_succ` (unit steps), `c_le`, `c_pos`.
* `class_succ_lt`: two occurrences of the same class have strictly increasing successors;
  `class_pair_injective`: the pairs `(g (c n), c (n+1))` are pairwise distinct.
* `class_freeze`: freeze lemma for classes.
* `succ_of_class_one`: if `g (c n) = 1` then `c (n+1) = cocc g n 1`, i.e. the `k`-th term of class 1
  is followed by `k` (claim (i) of the proj_S notes).
* `all_appear_of_class_one_recurs`: if `g 1 = 1` and class 1 occurs infinitely often, every positive
  integer occurs.
* `class_one_recurs_of_all_appear`: conversely, if `{x | g x = 1}` is infinite and every positive
  integer occurs, class 1 occurs infinitely often.
-/

namespace FactorCounting.Gen

variable (g : ℕ → ℕ)

/-- The next term after the list `l`. -/
def nextG (l : List ℕ) : ℕ := l.countP fun x => decide (g x ∣ g (l.getLastD 1))

/-- The first `n + 1` terms. -/
def preG : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => preG n ++ [nextG g (preG n)]

/-- The `n`-th term. -/
def c (n : ℕ) : ℕ := (preG g n).getLastD 1

/-- Class occurrences. -/
def cocc (n d : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => g (c g j) = d)).card

/-- Class counter. -/
def Dg (n x : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => g (c g j) ∣ x)).card

variable {g}

lemma c_succ_next (n : ℕ) : c g (n + 1) = nextG g (preG g n) := by simp [c, preG]

lemma preG_eq_map (n : ℕ) : preG g n = (List.range (n + 1)).map (c g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    simp [preG, c_succ_next]

lemma c_zero : c g 0 = 1 := rfl

theorem c_succ (n : ℕ) : c g (n + 1) = Dg g n (g (c g n)) := by
  rw [c_succ_next, nextG, show (preG g n).getLastD 1 = c g n from rfl, preG_eq_map,
    List.countP_map, Dg]
  exact countP_range_eq (fun j => g (c g j) ∣ g (c g n)) (n + 1)

lemma Dg_le (n x : ℕ) : Dg g n x ≤ n + 1 := by
  unfold Dg; exact (Finset.card_filter_le _ _).trans (by simp)

theorem c_le (n : ℕ) : c g n ≤ n + 1 := by
  cases n with
  | zero => simp [c_zero]
  | succ n => rw [c_succ]; exact (Dg_le n _).trans (by omega)

theorem c_pos (n : ℕ) : 0 < c g n := by
  cases n with
  | zero => simp [c_zero]
  | succ n =>
    rw [c_succ]; unfold Dg
    exact Finset.card_pos.mpr ⟨n, by simp⟩

lemma Dg_split {a b : ℕ} (x : ℕ) (hab : a ≤ b) :
    Dg g b x = Dg g a x + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ x)).card := by
  unfold Dg
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma cocc_split {a b : ℕ} (d : ℕ) (hab : a ≤ b) :
    cocc g b d = cocc g a d + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) = d)).card := by
  unfold cocc
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma Dg_succ (n x : ℕ) : Dg g (n + 1) x = Dg g n x + if g (c g (n + 1)) ∣ x then 1 else 0 := by
  rw [Dg_split x (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

lemma cocc_succ (n d : ℕ) : cocc g (n + 1) d = cocc g n d + if g (c g (n + 1)) = d then 1 else 0 := by
  rw [cocc_split d (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

lemma Dg_mono {a b : ℕ} (x : ℕ) (hab : a ≤ b) : Dg g a x ≤ Dg g b x := by
  rw [Dg_split x hab]; omega

/-- Class counter as a sum of class counts over divisors. -/
theorem Dg_eq_sum (n : ℕ) {x : ℕ} (hx : x ≠ 0) : Dg g n x = ∑ d ∈ x.divisors, cocc g n d := by
  unfold Dg cocc
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => g (c g j)) (t := x.divisors)]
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

/-- Successors of two occurrences of the same class: exact difference. -/
theorem class_succ_diff {a b : ℕ} (hab : a ≤ b) (h : g (c g a) = g (c g b)) :
    c g (b + 1) = c g (a + 1) +
      ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ g (c g b))).card := by
  rw [c_succ, c_succ, h, Dg_split _ hab]

theorem class_succ_lt {a b : ℕ} (hab : a < b) (h : g (c g a) = g (c g b)) :
    c g (a + 1) < c g (b + 1) := by
  rw [class_succ_diff hab.le h]
  have : b ∈ (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ g (c g b)) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hab, by omega⟩, dvd_rfl⟩
  have := Finset.card_pos.mpr ⟨b, this⟩
  omega

theorem class_pair_injective : Function.Injective (fun n => (g (c g n), c g (n + 1))) := by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := class_succ_lt h h1; omega
  · have := class_succ_lt h h1.symm; omega

/-- **Freeze lemma for classes.** -/
theorem class_freeze {a b s : ℕ} (hab : a ≤ b) (ha : g (c g a) = s) (hb : g (c g b) = s)
    (hfree : ∀ j, a < j → j ≤ b → g (c g j) ∣ s → g (c g j) = s) :
    c g (b + 1) + cocc g a s = c g (a + 1) + cocc g b s := by
  rw [class_succ_diff hab (ha.trans hb.symm), hb, cocc_split s hab]
  have : (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ s) =
      (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) = s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hfree j (by omega) (by omega) h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ dvd_rfl⟩
  rw [this]; omega

/-- **Claim (i).** A term of class 1 is followed by the number of class-1 terms so far. -/
theorem succ_of_class_one {n : ℕ} (h : g (c g n) = 1) : c g (n + 1) = cocc g n 1 := by
  rw [c_succ, h]
  unfold Dg cocc
  congr 1
  ext j
  simp [Nat.dvd_one]

lemma cocc_zero_one (hg1 : g 1 = 1) : cocc g 0 1 = 1 := by
  unfold cocc
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩; omega
  · rintro rfl; exact ⟨by omega, by rw [c_zero, hg1]⟩

/-- If `g 1 = 1` and class 1 occurs infinitely often, every positive integer occurs. -/
theorem all_appear_of_class_one_recurs (hg1 : g 1 = 1)
    (hinf : ∀ N, ∃ n > N, g (c g n) = 1) : ∀ k, 1 ≤ k → ∃ n, c g n = k := by
  intro k hk
  classical
  -- the class-1 counter is unbounded
  have hunb : ∀ m, ∃ n, m ≤ cocc g n 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn', fn'⟩ := hinf n
      refine ⟨n', ?_⟩
      rw [cocc_split 1 hn'.le]
      have : n' ∈ (Finset.Ico (n + 1) (n' + 1)).filter (fun j => g (c g j) = 1) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, fn'⟩
      have := Finset.card_pos.mpr ⟨n', this⟩
      omega
  have ex : ∃ n, k ≤ cocc g n 1 := hunb k
  set n := Nat.find ex
  have hn : k ≤ cocc g n 1 := Nat.find_spec ex
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- n = 0: cocc 0 1 = 1, so k = 1 and c 1 = 1
    have h01 : cocc g 0 1 = 1 := cocc_zero_one hg1
    rw [h0, h01] at hn
    exact ⟨0, by rw [c_zero]; omega⟩
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hprev : cocc g m 1 < k := by
      have := Nat.find_min ex (show m < n by omega); omega
    have hstep := cocc_succ (g := g) m 1
    rw [← hm] at hstep
    have hcl : g (c g n) = 1 := by
      by_contra hne; rw [if_neg hne] at hstep; omega
    rw [if_pos hcl] at hstep
    exact ⟨n + 1, by rw [succ_of_class_one hcl]; omega⟩

/-- Conversely: if infinitely many integers have class 1 and every positive integer occurs, class 1
occurs infinitely often. -/
theorem class_one_recurs_of_all_appear (hinfS : Set.Infinite {x | g x = 1})
    (hall : ∀ k, 1 ≤ k → ∃ n, c g n = k) : ∀ N, ∃ n > N, g (c g n) = 1 := by
  intro N
  -- pick a class-1 integer x > N + 1; it occurs at a time n with c n = x ≤ n + 1
  obtain ⟨x, hx, hxN⟩ := hinfS.exists_gt (N + 1)
  obtain ⟨n, hn⟩ := hall x (by omega)
  have := c_le (g := g) n
  exact ⟨n, by omega, by rw [hn]; exact hx⟩

/-- The original sequence is the instance `g = id`. -/
theorem preG_id (n : ℕ) : preG id n = pre n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [preG, pre, ih]; rfl

theorem c_id : c id = F := funext fun n => by rw [c, preG_id]; rfl

theorem cocc_id (n d : ℕ) : cocc id n d = occ n d := by
  unfold cocc occ; rw [c_id]; rfl

theorem Dg_id (n x : ℕ) : Dg id n x = D n x := by
  unfold Dg D; rw [c_id]; rfl

end FactorCounting.Gen
