import FactorCounting.RW.Gen

/-!
# Theorem A in the relation world, under NoRec (port of ClassA.lean)

Throughout, `g` is a divisor map, `ρ` a divisor relation, and **NoRec**: every class is visited only finitely often.

* `cl_le`: a class is at most its term (`g m ≤ m`).
* `last_classOne`: there is `T₁` after which class 1 is never visited.
* `minClass_le` (Lemma 2.1): the minimal classes are bounded.
* `cl_small_divisor`, `cl_confine` (Lemma 2.2): after `T₁`, every term has a divisor in `[2, B]`, so no
  term after `T₁` is `≡ 1 mod P` with `P = (B+2)!`.
-/

set_option linter.unusedSectionVars false

namespace FactorCounting.RW

open FactorCounting.Gen (DivMap)

variable {ρ : ℕ → ℕ → Prop} [DecidableRel ρ] [IsDivRel ρ] {g : ℕ → ℕ}

/-- NoRec: every class is visited only finitely often. -/
def NoRec (ρ : ℕ → ℕ → Prop) [DecidableRel ρ] (g : ℕ → ℕ) : Prop := ∀ s, ∃ N, ∀ n > N, g (c ρ g n) ≠ s

lemma cl_le (hg : DivMap g) {m : ℕ} (hm : 1 ≤ m) : g m ≤ m :=
  Nat.le_of_dvd (by omega) (hg.dvd m hm)

lemma cl_pos (hg : DivMap g) (n : ℕ) : 1 ≤ g (c ρ g n) := hg.pos _ (c_pos n)

/-- A class is minimal if it is visited, is not 1, and no visited class other than 1 and itself
divides it. -/
def MinClass (ρ : ℕ → ℕ → Prop) [DecidableRel ρ] (g : ℕ → ℕ) (s : ℕ) : Prop :=
  (∃ t, g (c ρ g t) = s) ∧ s ≠ 1 ∧ ∀ j, ρ (g (c ρ g j)) s → g (c ρ g j) = 1 ∨ g (c ρ g j) = s

lemma last_classOne (h : NoRec ρ g) : ∃ T₁, ∀ n > T₁, g (c ρ g n) ≠ 1 := h 1

/-- Counting the relation events of a minimal class at its first visit: class-1 terms count only
if `ρ 1 s`. -/
lemma Dg_first_minClass {s t : ℕ} (hmin : MinClass ρ g s)
    (ht : g (c ρ g t) = s) (hfirst : ∀ j < t, g (c ρ g j) ≠ s) :
    Dg ρ g t s = (if ρ 1 s then cocc ρ g t 1 else 0) + 1 := by
  classical
  have hsplit : (Finset.range (t + 1)).filter (fun j => ρ (g (c ρ g j)) s) =
      (Finset.range (t + 1)).filter (fun j => g (c ρ g j) = 1 ∧ ρ 1 s) ∪ {t} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hd⟩
      rcases hmin.2.2 j hd with h1 | h1
      · exact Or.inl ⟨hj, h1, h1 ▸ hd⟩
      · right; by_contra hne; exact hfirst j (by omega) h1
    · rintro (⟨hj, h1, h1s⟩ | rfl)
      · exact ⟨hj, h1 ▸ h1s⟩
      · exact ⟨by omega, ht ▸ IsDivRel.refl _⟩
  unfold Dg
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs with h1s
    · simp [cocc, h1s]
    · simp [h1s]
  · rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_filter, not_and]
    intro _ h _; exact hmin.2.1 (ht ▸ h)

/-- **Lemma 2.1.** Under NoRec the minimal classes are bounded. -/
theorem minClass_le (hg : DivMap g) (h : NoRec ρ g) : ∃ B, ∀ s, MinClass ρ g s → s ≤ B := by
  classical
  obtain ⟨T₁, hT₁⟩ := last_classOne h
  set A := cocc ρ g T₁ 1
  -- the value A + 1 has a class visited finitely often
  obtain ⟨N', hN'⟩ := h (g (A + 1))
  refine ⟨T₁ + N' + 1, fun s hmin => ?_⟩
  obtain ⟨t0, ht0⟩ := hmin.1
  have ex : ∃ t, g (c ρ g t) = s := ⟨t0, ht0⟩
  set t := Nat.find ex
  have ht : g (c ρ g t) = s := Nat.find_spec ex
  have hfirst : ∀ j < t, g (c ρ g j) ≠ s := fun j hj => Nat.find_min ex hj
  have hsle : s ≤ t + 1 := ht ▸ (cl_le hg (c_pos t)).trans (c_le t)
  by_cases htT : t ≤ T₁
  · omega
  · push Not at htT
    -- after T₁ the class-1 count is frozen at A
    have hA : cocc ρ g t 1 = A := by
      rw [cocc_split 1 htT.le]
      have : (Finset.Ico (T₁ + 1) (t + 1)).filter (fun j => g (c ρ g j) = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j hj; rw [Finset.mem_Ico] at hj
        exact hT₁ j (by omega)
      rw [this]; simp [A]
    have hsucc : c ρ g (t + 1) = (if ρ 1 s then A else 0) + 1 := by
      rw [c_succ, ht, Dg_first_minClass hmin ht hfirst, hA]
    split_ifs at hsucc with h1s
    · have : t + 1 ≤ N' := by
        by_contra hc; push Not at hc
        exact hN' (t + 1) hc (by rw [hsucc])
      omega
    · -- the value 1 has class 1, which is not visited after `T₁`
      exfalso
      exact hT₁ (t + 1) (by omega) (by rw [hsucc, zero_add, hg.one])

/-- **Lemma 2.2 (small divisor).** Every visited class other than 1 has a divisor in `[2, B]`. -/
theorem cl_small_divisor (hg : DivMap g) (h : NoRec ρ g) :
    ∃ B, ∀ n, g (c ρ g n) ≠ 1 → ∃ e, 2 ≤ e ∧ e ≤ B ∧ e ∣ c ρ g n := by
  obtain ⟨B, hB⟩ := minClass_le hg h
  refine ⟨B, ?_⟩
  -- strong induction on the class value
  have key : ∀ s, ∀ n, g (c ρ g n) = s → s ≠ 1 → ∃ e, 2 ≤ e ∧ e ≤ B ∧ e ∣ s := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro n hn hs1
    have hspos : 1 ≤ s := hn ▸ cl_pos (ρ := ρ) hg n
    by_cases hm : ∀ j, ρ (g (c ρ g j)) s → g (c ρ g j) = 1 ∨ g (c ρ g j) = s
    · exact ⟨s, by omega, hB s ⟨⟨n, hn⟩, hs1, hm⟩, dvd_rfl⟩
    · push Not at hm
      obtain ⟨j, hjd, hj1, hjs⟩ := hm
      have hjpos := cl_pos (ρ := ρ) hg j
      have hlt : g (c ρ g j) < s := lt_of_le_of_ne (Nat.le_of_dvd (by omega) (IsDivRel.dvd (ρ := ρ) hjd)) hjs
      obtain ⟨e, he2, heB, hed⟩ := ih _ hlt j rfl hj1
      exact ⟨e, he2, heB, hed.trans (IsDivRel.dvd (ρ := ρ) hjd)⟩
  intro n hn1
  obtain ⟨e, he2, heB, hed⟩ := key _ n rfl hn1
  exact ⟨e, he2, heB, hed.trans (hg.dvd _ (c_pos n))⟩

/-- **Lemma 2.2 (confinement).** -/
theorem cl_confine (hg : DivMap g) (h : NoRec ρ g) :
    ∃ P T₁, 2 ≤ P ∧ ∀ n > T₁, c ρ g n % P ≠ 1 := by
  obtain ⟨B, hB⟩ := cl_small_divisor hg h
  obtain ⟨T₁, hT₁⟩ := last_classOne h
  refine ⟨(B + 2).factorial, T₁, ?_, fun n hn hmod => ?_⟩
  · have := Nat.self_le_factorial (B + 2); omega
  obtain ⟨e, he2, heB, hed⟩ := hB n (hT₁ n hn)
  have h1 : e ∣ (B + 2).factorial := Nat.dvd_factorial (by omega) (by omega)
  have h2 : e ∣ c ρ g n % (B + 2).factorial := (Nat.dvd_mod_iff h1).mpr hed
  rw [hmod] at h2
  have := Nat.le_of_dvd one_pos h2
  omega

/-- Class runs: between two visits of a class `s` with no other subclass event in between, every
integer from the first successor to the last is a term (at a time in `(a, b+1]`). -/
theorem cl_run_values {a s : ℕ} (ha : g (c ρ g a) = s) :
    ∀ b, a ≤ b → g (c ρ g b) = s → (∀ j, a < j → j ≤ b → ρ (g (c ρ g j)) s → g (c ρ g j) = s) →
    ∀ y, c ρ g (a + 1) ≤ y → y ≤ c ρ g (b + 1) → ∃ n, a < n ∧ n ≤ b + 1 ∧ c ρ g n = y := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hab hb hfree y hy1 hy2
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨a + 1, by omega, le_rfl, by omega⟩
  · classical
    let S := (Finset.Ico a b).filter (fun j => g (c ρ g j) = s)
    have hS : S.Nonempty := ⟨a, by simp [S, ha, hlt]⟩
    have hb'mem : S.max' hS ∈ S := S.max'_mem hS
    set b' := S.max' hS with hb'def
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hb'mem
    have hmax : ∀ j, a ≤ j → j < b → g (c ρ g j) = s → j ≤ b' := fun j h1 h2 h3 =>
      S.le_max' j (by simp [S, h1, h2, h3])
    have hfr := class_freeze (a := b') (b := b) hb'mem.1.2.le hb'mem.2 hb
      (fun j h1 h2 h3 => hfree j (by omega) h2 h3)
    have hocc : cocc ρ g b s = cocc ρ g b' s + 1 := by
      rw [cocc_split s hb'mem.1.2.le]
      congr 1
      rw [Finset.card_eq_one]
      refine ⟨b, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_contra hne
        have := hmax j (by omega) (by omega) h3
        omega
      · rintro rfl
        exact ⟨⟨by omega, by omega⟩, hb⟩
    have hstep : c ρ g (b + 1) = c ρ g (b' + 1) + 1 := by omega
    by_cases hc : y = c ρ g (b + 1)
    · exact ⟨b + 1, by omega, le_rfl, hc.symm⟩
    · obtain ⟨n, hn1, hn2, hn3⟩ := ih b' hb'mem.1.2 hb'mem.1.1 hb'mem.2
        (fun j h1 h2 h3 => hfree j h1 (by omega) h3) y hy1 (by omega)
      exact ⟨n, hn1, by omega, hn3⟩

/-- **Lemma 2.3 (run bound).** -/
theorem cl_run_bound (hg : DivMap g) (h : NoRec ρ g) :
    ∃ P T₁, 2 ≤ P ∧ (∀ n > T₁, g (c ρ g n) ≠ 1) ∧
      ∀ a b s, T₁ < a → a ≤ b → g (c ρ g a) = s → g (c ρ g b) = s →
      (∀ j, a < j → j ≤ b → ρ (g (c ρ g j)) s → g (c ρ g j) = s) → cocc ρ g b s + 1 < cocc ρ g a s + P := by
  obtain ⟨B, hB⟩ := cl_small_divisor hg h
  obtain ⟨T₁, hT₁⟩ := last_classOne h
  set P := (B + 2).factorial
  have hP2 : 2 ≤ P := by have := Nat.self_le_factorial (B + 2); omega
  have hconf : ∀ n > T₁, c ρ g n % P ≠ 1 := by
    intro n hn hmod
    obtain ⟨e, he2, heB, hed⟩ := hB n (hT₁ n hn)
    have h1 : e ∣ P := Nat.dvd_factorial (by omega) (by omega)
    have h2 : e ∣ c ρ g n % P := (Nat.dvd_mod_iff h1).mpr hed
    rw [hmod] at h2
    have := Nat.le_of_dvd one_pos h2
    omega
  refine ⟨P, T₁, hP2, hT₁, fun a b s haT hab ha hb hfree => ?_⟩
  have hfr := class_freeze hab ha hb hfree
  by_contra hcon
  push Not at hcon
  set y0 := c ρ g (a + 1)
  obtain ⟨q, r, hr, hqr⟩ : ∃ q r, r < P ∧ P * q + r = y0 - 1 + (P - 1) :=
    ⟨(y0 - 1 + (P - 1)) / P, (y0 - 1 + (P - 1)) % P, Nat.mod_lt _ (by omega), Nat.div_add_mod _ _⟩
  have hy0 : 1 ≤ y0 := c_pos _
  set z := P * q with hz
  have hx1 : (z + 1) % P = 1 := by
    rw [hz, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨n, hn1, hn2, hn3⟩ := cl_run_values ha b hab hb hfree (z + 1) (by omega) (by omega)
  exact hconf n (by omega) (hn3 ▸ hx1)

/-- Class events of proper subclasses `> 1` of `v` up to time `N`. -/
def Ecl (ρ : ℕ → ℕ → Prop) [DecidableRel ρ] (g : ℕ → ℕ) (N v : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun j => ρ (g (c ρ g j)) v ∧ g (c ρ g j) ≠ v ∧ g (c ρ g j) ≠ 1)).card

lemma cl_window_le {P T₁ : ℕ}
    (hP : ∀ a b s, T₁ < a → a ≤ b → g (c ρ g a) = s → g (c ρ g b) = s →
      (∀ j, a < j → j ≤ b → ρ (g (c ρ g j)) s → g (c ρ g j) = s) → cocc ρ g b s + 1 < cocc ρ g a s + P)
    {c0 N v : ℕ} (hT : T₁ ≤ c0) (hcN : c0 ≤ N)
    (hfree : ∀ j, c0 < j → j ≤ N → ρ (g (c ρ g j)) v → g (c ρ g j) = v) :
    cocc ρ g N v ≤ cocc ρ g c0 v + (P - 1) := by
  classical
  set W := (Finset.Ico (c0 + 1) (N + 1)).filter (fun j => g (c ρ g j) = v) with hW
  rw [cocc_split v hcN]
  rcases W.eq_empty_or_nonempty with hW0 | hWne
  · rw [← hW, hW0]; simp
  · set a := W.min' hWne
    set b := W.max' hWne
    have ha : a ∈ W := W.min'_mem hWne
    have hb : b ∈ W := W.max'_mem hWne
    simp only [hW, Finset.mem_filter, Finset.mem_Ico] at ha hb
    have hab : a ≤ b := W.min'_le_max' hWne
    have hWcount : W.card + cocc ρ g c0 v = cocc ρ g b v := by
      rw [cocc_split v (show c0 ≤ b by omega)]
      have : (Finset.Ico (c0 + 1) (b + 1)).filter (fun j => g (c ρ g j) = v) = W := by
        ext j
        simp only [hW, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have : j ≤ b := W.le_max' j
            (by simp only [hW, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, h3⟩)
          exact ⟨⟨h1, by omega⟩, h3⟩
      rw [this]; ring
    have hocca : cocc ρ g a v = cocc ρ g c0 v + 1 := by
      rw [cocc_split v (show c0 ≤ a by omega)]
      congr 1
      rw [Finset.card_eq_one]
      refine ⟨a, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have : a ≤ j := W.min'_le j
          (by simp only [hW, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, by omega⟩, h3⟩)
        omega
      · rintro rfl; exact ⟨⟨ha.1.1, by omega⟩, ha.2⟩
    have hrun := hP a b v (by omega) hab ha.2 hb.2 (fun j hj1 hj2 hdv => hfree j (by omega) (by omega) hdv)
    have : W.card ≤ P - 1 := by omega
    rw [← hW] at *
    omega

/-- **Lemma 2.4, recursion.** `cocc N v ≤ (T₁ + 1) + (P - 1)(1 + Ecl N v)` for every `v`. -/
theorem cl_occ_le_mul (hg : DivMap g) (h : NoRec ρ g) :
    ∃ P T₁, 2 ≤ P ∧ (∀ n > T₁, g (c ρ g n) ≠ 1) ∧
      ∀ v N, cocc ρ g N v ≤ (T₁ + 1) + (P - 1) * (1 + Ecl ρ g N v) := by
  obtain ⟨P, T₁, hP2, hT₁, hP⟩ := cl_run_bound hg h
  refine ⟨P, T₁, hP2, hT₁, fun v N => ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  classical
  have hle_cocc : ∀ M, cocc ρ g M v ≤ M + 1 := fun M => by
    unfold cocc; exact (Finset.card_filter_le _ _).trans (by simp)
  by_cases hNT : N ≤ T₁
  · have := hle_cocc N; omega
  push Not at hNT
  set Z := (Finset.Ioc T₁ N).filter (fun j => ρ (g (c ρ g j)) v ∧ g (c ρ g j) ≠ v) with hZ
  rcases Z.eq_empty_or_nonempty with hZ0 | hZne
  · have hwin := cl_window_le hP (c0 := T₁) (N := N) (v := v) le_rfl hNT.le
      (fun j hj1 hj2 hdv => by
        by_contra hne
        have : j ∈ Z := by simp only [hZ, Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨hj1, hj2⟩, hdv, hne⟩
        rw [hZ0] at this; simp at this)
    have := hle_cocc T₁
    have : (P - 1) ≤ (P - 1) * (1 + Ecl ρ g N v) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · set j0 := Z.max' hZne
    have hj0 : j0 ∈ Z := Z.max'_mem hZne
    simp only [hZ, Finset.mem_filter, Finset.mem_Ioc] at hj0
    obtain ⟨i, hi⟩ : ∃ i, j0 = i + 1 := ⟨j0 - 1, by omega⟩
    have ih' := ih i (by omega)
    have hwin := cl_window_le hP (c0 := j0) (N := N) (v := v) (by omega) hj0.1.2
      (fun j hj1 hj2 hdv => by
        by_contra hne
        have : j ≤ j0 := Z.le_max' j
          (by simp only [hZ, Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨by omega, hj2⟩, hdv, hne⟩)
        omega)
    have hoccj0 : cocc ρ g j0 v = cocc ρ g i v := by
      rw [hi, cocc_succ, if_neg (by rw [← hi]; exact hj0.2.2)]; simp
    have hEN : Ecl ρ g i v + 1 ≤ Ecl ρ g N v := by
      unfold Ecl
      have hsplit : (Finset.range (N + 1)).filter
            (fun j => ρ (g (c ρ g j)) v ∧ g (c ρ g j) ≠ v ∧ g (c ρ g j) ≠ 1) ⊇
          insert j0 ((Finset.range (i + 1)).filter
            (fun j => ρ (g (c ρ g j)) v ∧ g (c ρ g j) ≠ v ∧ g (c ρ g j) ≠ 1)) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with rfl | hj
        · exact ⟨by omega, hj0.2.1, hj0.2.2, hT₁ _ hj0.1.1⟩
        · exact ⟨by omega, hj.2⟩
      have := Finset.card_le_card hsplit
      rw [Finset.card_insert_of_notMem (by simp; omega)] at this
      exact this
    have : (P - 1) * (1 + Ecl ρ g i v) + (P - 1) ≤ (P - 1) * (1 + Ecl ρ g N v) := by
      have : (P - 1) * (1 + Ecl ρ g i v) + (P - 1) = (P - 1) * (1 + (Ecl ρ g i v + 1)) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    omega

end FactorCounting.RW
