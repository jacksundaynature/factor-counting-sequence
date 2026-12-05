import FactorCounting.ClassS

/-!
# Generic relation world (notes/08b, S.3 design)

For a relation `ρ` on ℕ with `ρ x x` and `ρ x y → x ∣ y` (no transitivity), and a map `g`, define
`c 0 = 1`, `c (n+1) = #{ j ≤ n : ρ (g (c j)) (g (c n)) }`.
* `ρ = (∣)` is the class-map world `Gen.c g` (Theorem S);
* `g = id`, `ρ y z := y ∣ z ∧ Ω (z / y) ≤ k` is the depth-`k` world (S.3).

Generic API (only `IsRefl ℕ ρ` is assumed, except for `Dg_eq_sum`, `Dg_le_sum`,
`succ_of_class_one`, `all_appear_of_class_one_recurs`, which need `IsDivRel ρ`), ported from `Gen.lean`, `GenCounter.lean`, `ProjSRenewal.lean` with `∣` replaced by `ρ`.
The only change of substance: `Dg_eq_sum` becomes a sum over the divisors `d` of `x` with `ρ d x`
(`Dg_le_sum` is the bound by the full divisor sum).
-/

set_option linter.unusedSectionVars false

namespace FactorCounting.RW

open FactorCounting.Gen (DivMap)

/-- Divisor relations: reflexive and contained in divisibility. -/
class IsDivRel (ρ : ℕ → ℕ → Prop) : Prop where
  refl : ∀ x, ρ x x
  dvd : ∀ {x y}, ρ x y → x ∣ y

instance : IsDivRel (· ∣ ·) := ⟨fun _ => dvd_rfl, id⟩

/-- Divisor relations are reflexive; the generic API below needs only reflexivity. -/
instance (priority := 100) IsDivRel.toIsRefl (ρ : ℕ → ℕ → Prop) [IsDivRel ρ] : IsRefl ℕ ρ :=
  ⟨IsDivRel.refl⟩

variable (ρ : ℕ → ℕ → Prop) [DecidableRel ρ] (g : ℕ → ℕ)

def nextG (l : List ℕ) : ℕ := l.countP fun x => decide (ρ (g x) (g (l.getLastD 1)))

/-- The first `n + 1` terms. -/
def preG : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => preG n ++ [nextG ρ g (preG n)]

/-- The `n`-th term. -/
def c (n : ℕ) : ℕ := (preG ρ g n).getLastD 1

/-- Class occurrences. -/
def cocc (n d : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => g (c ρ g j) = d)).card

/-- Class counter. -/
def Dg (n x : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => ρ (g (c ρ g j)) x)).card

variable {ρ g} [IsRefl ℕ ρ]

lemma c_succ_next (n : ℕ) : c ρ g (n + 1) = nextG ρ g (preG ρ g n) := by simp [c, preG]

lemma preG_eq_map (n : ℕ) : preG ρ g n = (List.range (n + 1)).map (c ρ g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    simp [preG, c_succ_next]

lemma c_zero : c ρ g 0 = 1 := rfl

theorem c_succ (n : ℕ) : c ρ g (n + 1) = Dg ρ g n (g (c ρ g n)) := by
  rw [c_succ_next, nextG, show (preG ρ g n).getLastD 1 = c ρ g n from rfl, preG_eq_map,
    List.countP_map, Dg]
  exact countP_range_eq (fun j => ρ (g (c ρ g j)) (g (c ρ g n))) (n + 1)

lemma Dg_le (n x : ℕ) : Dg ρ g n x ≤ n + 1 := by
  unfold Dg; exact (Finset.card_filter_le _ _).trans (by simp)

theorem c_le (n : ℕ) : c ρ g n ≤ n + 1 := by
  cases n with
  | zero => simp [c_zero]
  | succ n => rw [c_succ]; exact (Dg_le n _).trans (by omega)

theorem c_pos (n : ℕ) : 0 < c ρ g n := by
  cases n with
  | zero => simp [c_zero]
  | succ n =>
    rw [c_succ]; unfold Dg
    exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨by simp, refl_of ρ _⟩⟩

lemma Dg_split {a b : ℕ} (x : ℕ) (hab : a ≤ b) :
    Dg ρ g b x = Dg ρ g a x + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => ρ (g (c ρ g j)) x)).card := by
  unfold Dg
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma cocc_split {a b : ℕ} (d : ℕ) (hab : a ≤ b) :
    cocc ρ g b d = cocc ρ g a d + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c ρ g j) = d)).card := by
  unfold cocc
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma Dg_succ (n x : ℕ) : Dg ρ g (n + 1) x = Dg ρ g n x + if ρ (g (c ρ g (n + 1))) x then 1 else 0 := by
  rw [Dg_split x (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

lemma cocc_succ (n d : ℕ) : cocc ρ g (n + 1) d = cocc ρ g n d + if g (c ρ g (n + 1)) = d then 1 else 0 := by
  rw [cocc_split d (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

lemma Dg_mono {a b : ℕ} (x : ℕ) (hab : a ≤ b) : Dg ρ g a x ≤ Dg ρ g b x := by
  rw [Dg_split x hab]; omega

/-- Class counter as a sum of class counts over the divisors `d` of `x` with `ρ d x`. -/
theorem Dg_eq_sum [IsDivRel ρ] (n : ℕ) {x : ℕ} (hx : x ≠ 0) :
    Dg ρ g n x = ∑ d ∈ x.divisors.filter (fun d => ρ d x), cocc ρ g n d := by
  unfold Dg cocc
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => g (c ρ g j))
    (t := x.divisors.filter (fun d => ρ d x))]
  · apply Finset.sum_congr rfl
    intro d hd
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ (Finset.mem_filter.mp hd).2⟩, h2⟩
  · intro j hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hj
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨IsDivRel.dvd hj.2, hx⟩, hj.2⟩

/-- The class counter is at most the full divisor sum of class counts. -/
theorem Dg_le_sum [IsDivRel ρ] (n : ℕ) {x : ℕ} (hx : x ≠ 0) : Dg ρ g n x ≤ ∑ d ∈ x.divisors, cocc ρ g n d := by
  rw [Dg_eq_sum n hx]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Successors of two occurrences of the same class: exact difference. -/
theorem class_succ_diff {a b : ℕ} (hab : a ≤ b) (h : g (c ρ g a) = g (c ρ g b)) :
    c ρ g (b + 1) = c ρ g (a + 1) +
      ((Finset.Ico (a + 1) (b + 1)).filter (fun j => ρ (g (c ρ g j)) (g (c ρ g b)))).card := by
  rw [c_succ, c_succ, h, Dg_split _ hab]

theorem class_succ_lt {a b : ℕ} (hab : a < b) (h : g (c ρ g a) = g (c ρ g b)) :
    c ρ g (a + 1) < c ρ g (b + 1) := by
  rw [class_succ_diff hab.le h]
  have : b ∈ (Finset.Ico (a + 1) (b + 1)).filter (fun j => ρ (g (c ρ g j)) (g (c ρ g b))) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hab, by omega⟩, refl_of ρ _⟩
  have := Finset.card_pos.mpr ⟨b, this⟩
  omega

theorem class_pair_injective : Function.Injective (fun n => (g (c ρ g n), c ρ g (n + 1))) := by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := class_succ_lt h h1; omega
  · have := class_succ_lt h h1.symm; omega

/-- **Freeze lemma for classes.** -/
theorem class_freeze {a b s : ℕ} (hab : a ≤ b) (ha : g (c ρ g a) = s) (hb : g (c ρ g b) = s)
    (hfree : ∀ j, a < j → j ≤ b → ρ (g (c ρ g j)) s → g (c ρ g j) = s) :
    c ρ g (b + 1) + cocc ρ g a s = c ρ g (a + 1) + cocc ρ g b s := by
  rw [class_succ_diff hab (ha.trans hb.symm), hb, cocc_split s hab]
  have : (Finset.Ico (a + 1) (b + 1)).filter (fun j => ρ (g (c ρ g j)) s) =
      (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c ρ g j) = s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hfree j (by omega) (by omega) h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ refl_of ρ _⟩
  rw [this]; omega

/-- **Claim (i).** A term of class 1 is followed by the number of class-1 terms so far. -/
theorem succ_of_class_one [IsDivRel ρ] {n : ℕ} (h : g (c ρ g n) = 1) : c ρ g (n + 1) = cocc ρ g n 1 := by
  rw [c_succ, h]
  unfold Dg cocc
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.dvd_one.mp (IsDivRel.dvd h2)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ refl_of ρ _⟩

lemma cocc_zero_one (hg1 : g 1 = 1) : cocc ρ g 0 1 = 1 := by
  unfold cocc
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩; omega
  · rintro rfl; exact ⟨by omega, by rw [c_zero, hg1]⟩

/-- If `g 1 = 1` and class 1 occurs infinitely often, every positive integer occurs. -/
theorem all_appear_of_class_one_recurs [IsDivRel ρ] (hg1 : g 1 = 1)
    (hinf : ∀ N, ∃ n > N, g (c ρ g n) = 1) : ∀ k, 1 ≤ k → ∃ n, c ρ g n = k := by
  intro k hk
  classical
  -- the class-1 counter is unbounded
  have hunb : ∀ m, ∃ n, m ≤ cocc ρ g n 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn', fn'⟩ := hinf n
      refine ⟨n', ?_⟩
      rw [cocc_split 1 hn'.le]
      have : n' ∈ (Finset.Ico (n + 1) (n' + 1)).filter (fun j => g (c ρ g j) = 1) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, fn'⟩
      have := Finset.card_pos.mpr ⟨n', this⟩
      omega
  have ex : ∃ n, k ≤ cocc ρ g n 1 := hunb k
  set n := Nat.find ex
  have hn : k ≤ cocc ρ g n 1 := Nat.find_spec ex
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- n = 0: cocc 0 1 = 1, so k = 1 and c 1 = 1
    have h01 : cocc ρ g 0 1 = 1 := cocc_zero_one hg1
    rw [h0, h01] at hn
    exact ⟨0, by rw [c_zero]; omega⟩
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hprev : cocc ρ g m 1 < k := by
      have := Nat.find_min ex (show m < n by omega); omega
    have hstep := cocc_succ (ρ := ρ) (g := g) m 1
    rw [← hm] at hstep
    have hcl : g (c ρ g n) = 1 := by
      by_contra hne; rw [if_neg hne] at hstep; omega
    rw [if_pos hcl] at hstep
    exact ⟨n + 1, by rw [succ_of_class_one hcl]; omega⟩

/-- Conversely: if infinitely many integers have class 1 and every positive integer occurs, class 1
occurs infinitely often. -/
theorem class_one_recurs_of_all_appear (hinfS : Set.Infinite {x | g x = 1})
    (hall : ∀ k, 1 ≤ k → ∃ n, c ρ g n = k) : ∀ N, ∃ n > N, g (c ρ g n) = 1 := by
  intro N
  -- pick a class-1 integer x > N + 1; it occurs at a time n with c n = x ≤ n + 1
  obtain ⟨x, hx, hxN⟩ := hinfS.exists_gt (N + 1)
  obtain ⟨n, hn⟩ := hall x (by omega)
  have := c_le (ρ := ρ) (g := g) n
  exact ⟨n, by omega, by rw [hn]; exact hx⟩


/-- Events of strictly smaller classes dividing `s`. -/
def Eg (ρ : ℕ → ℕ → Prop) [DecidableRel ρ] (g : ℕ → ℕ) (n s : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun j => ρ (g (c ρ g j)) s ∧ g (c ρ g j) ≠ s)).card

lemma Dg_eq_cocc_add_Eg (n s : ℕ) : Dg ρ g n s = cocc ρ g n s + Eg ρ g n s := by
  unfold Dg cocc Eg
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : g (c ρ g j) = s
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, h2 ▸ refl_of ρ _⟩
      · exact ⟨h1, h2⟩
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2.2 h1

lemma Dg_zero_le (s : ℕ) : Dg ρ g 0 s ≤ 1 := by
  have := Dg_le (ρ := ρ) (g := g) 0 s; omega

theorem gen_counter_hit_exists {s a N y : ℕ} (haN : a ≤ N) (hy1 : Dg ρ g a s < y)
    (hy2 : y ≤ Dg ρ g N s) : ∃ t, a < t ∧ t ≤ N ∧ ρ (g (c ρ g t)) s ∧ Dg ρ g t s = y := by
  classical
  have ex : ∃ k, y ≤ Dg ρ g (a + k) s := ⟨N - a, by rw [show a + (N - a) = N by omega]; exact hy2⟩
  set k := Nat.find ex
  have hk : y ≤ Dg ρ g (a + k) s := Nat.find_spec ex
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hk; simp at hk; omega
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hprev : Dg ρ g (a + k') s < y := by
    have := Nat.find_min ex (show k' < k by omega); omega
  have hkN : k ≤ N - a := Nat.find_min' ex (by rw [show a + (N - a) = N by omega]; exact hy2)
  have hstep := Dg_succ (ρ := ρ) (g := g) (a + k') s
  rw [show a + k' + 1 = a + k by omega] at hstep
  have hdv : ρ (g (c ρ g (a + k))) s := by
    by_contra hnd; rw [if_neg hnd] at hstep; omega
  rw [if_pos hdv] at hstep
  exact ⟨a + k, by omega, by omega, hdv, by omega⟩

theorem gen_counter_hit_unique {s t t' : ℕ} (ht : ρ (g (c ρ g t)) s) (ht' : ρ (g (c ρ g t')) s)
    (hD : Dg ρ g t s = Dg ρ g t' s) : t = t' := by
  by_contra hne
  wlog h : t < t' generalizing t t'
  · exact this ht' ht hD.symm (Ne.symm hne) (by omega)
  rw [Dg_split s h.le] at hD
  have : t' ∈ (Finset.Ico (t + 1) (t' + 1)).filter (fun j => ρ (g (c ρ g j)) s) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, ht'⟩
  have := Finset.card_pos.mpr ⟨t', this⟩
  omega

open Classical in
theorem gen_nonvalue_count_le {s n Y : ℕ} (hY : 1 ≤ Y) :
    ((Finset.Ioc Y (Dg ρ g n s)).filter (fun y => ∀ m, c ρ g m ≠ y)).card ≤ Eg ρ g n s := by
  have hex : ∀ y ∈ (Finset.Ioc Y (Dg ρ g n s)).filter (fun y => ∀ m, c ρ g m ≠ y),
      ∃ t, 0 < t ∧ t ≤ n ∧ ρ (g (c ρ g t)) s ∧ Dg ρ g t s = y := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hy
    have := Dg_zero_le (ρ := ρ) (g := g) s
    exact gen_counter_hit_exists (Nat.zero_le n) (by omega) hy.1.2
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ (Finset.Ioc Y (Dg ρ g n s)).filter (fun y => ∀ m, c ρ g m ≠ y),
      τ y ∈ (Finset.range (n + 1)).filter (fun j => ρ (g (c ρ g j)) s ∧ g (c ρ g j) ≠ s) := by
    intro y hy
    obtain ⟨_, h2, h3, h4⟩ := hτ y hy
    simp only [Finset.mem_filter] at hy
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, h3, fun hs => hy.2 (τ y + 1) ?_⟩
    rw [c_succ, hs, h4]
  have hinj : Set.InjOn τ ((Finset.Ioc Y (Dg ρ g n s)).filter (fun y => ∀ m, c ρ g m ≠ y) : Set ℕ) := by
    intro a ha b hb hab
    rw [← (hτ a ha).2.2.2, ← (hτ b hb).2.2.2, hab]
  exact Finset.card_le_card_of_injOn τ hmaps hinj

lemma coprime_count_blocks' (R k q : ℕ) :
    ((Finset.Ico k (k + R * q)).filter (fun x => R.Coprime x)).card = R.totient * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k + R * (q + 1) = (k + R * q) + R by ring]
    rw [← Finset.Ico_union_Ico_eq_Ico (by omega : k ≤ k + R * q) (by omega : k + R * q ≤ k + R * q + R),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, Nat.filter_coprime_Ico_eq_totient]
    ring

open Classical in
/-- **Generic density bound (C8 type).** -/
theorem gen_density_bound {R Y : ℕ} (hR : 0 < R) (hY : 1 ≤ Y)
    (hnon : ∀ m, Y < c ρ g m → ¬ R.Coprime (c ρ g m)) (n s : ℕ) :
    R.totient * (cocc ρ g n s + Eg ρ g n s) ≤ R * Eg ρ g n s + R * R.totient + R.totient * Y := by
  set A := cocc ρ g n s + Eg ρ g n s
  have hD : Dg ρ g n s = A := Dg_eq_cocc_add_Eg n s
  rcases Nat.lt_or_ge A (Y + 1) with hAY | hAY
  · -- small A
    have : R.totient * A ≤ R.totient * Y := Nat.mul_le_mul_left _ (by omega)
    omega
  set q := (A - Y) / R
  have hsub : (Finset.Ico (Y + 1) (Y + 1 + R * q)).filter (fun x => R.Coprime x) ⊆
      (Finset.Ioc Y (Dg ρ g n s)).filter (fun y => ∀ m, c ρ g m ≠ y) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have hRq : R * q ≤ A - Y := Nat.mul_div_le (A - Y) R
    refine ⟨⟨by omega, by omega⟩, fun m hm => ?_⟩
    exact hnon m (by omega) (hm ▸ hx.2)
  have h1 := Finset.card_le_card hsub
  rw [coprime_count_blocks'] at h1
  have h3 : R.totient * q ≤ Eg ρ g n s := h1.trans (gen_nonvalue_count_le hY)
  have h4 : A - Y < R * (q + 1) := Nat.lt_mul_div_succ (A - Y) hR
  have hφR : R.totient ≤ R := Nat.totient_le R
  have h5 : R.totient * (A - Y) ≤ R * Eg ρ g n s + R * R.totient := by
    calc R.totient * (A - Y) ≤ R.totient * (R * (q + 1)) := Nat.mul_le_mul_left _ h4.le
      _ = R * (R.totient * q) + R * R.totient := by ring
      _ ≤ R * Eg ρ g n s + R * R.totient := by gcongr
  have h6 : R.totient * A = R.totient * (A - Y) + R.totient * Y := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

lemma class_returns {s i : ℕ} (fi : g (c ρ g i) = s) (inf : ∀ N, ∃ n > N, g (c ρ g n) = s)
    (stable : ∀ n > i, ρ (g (c ρ g n)) s → g (c ρ g n) = s) (k : ℕ) :
    ∃ n ≥ i, g (c ρ g n) = s ∧ Dg ρ g n s = Dg ρ g i s + k := by
  induction k with
  | zero => exact ⟨i, le_rfl, fi, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn, fn, sn⟩ := ih
    classical
    let j := Nat.find (inf n)
    have hj : n < j ∧ g (c ρ g j) = s := Nat.find_spec (inf n)
    refine ⟨j, by omega, hj.2, ?_⟩
    rw [Dg_split s (by omega : n ≤ j), sn]
    have : (Finset.Ico (n + 1) (j + 1)).filter (fun t => ρ (g (c ρ g t)) s) = {j} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hd⟩
        have ft := stable t (by omega) hd
        have : j ≤ t := Nat.find_min' (inf n) ⟨by omega, ft⟩
        omega
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, hj.2 ▸ refl_of ρ _⟩
    rw [this]; simp; omega

/-- Finitely many classes that each occur finitely often all stop after some time. -/
lemma eventually_avoid_set (D : Finset ℕ) (h : ∀ d ∈ D, ∃ N, ∀ n > N, g (c ρ g n) ≠ d) :
    ∃ N, ∀ n > N, g (c ρ g n) ∉ D := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => Finset.notMem_empty _⟩
  | insert d D hd ih =>
    obtain ⟨N1, h1⟩ := ih (fun e he => h e (Finset.mem_insert_of_mem he))
    obtain ⟨N2, h2⟩ := h d (Finset.mem_insert_self _ _)
    refine ⟨max N1 N2, fun n hn hmem => ?_⟩
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact h2 n (by omega) h'
    · exact h1 n (by omega) h'

end FactorCounting.RW
