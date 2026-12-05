import FactorCounting.Sqf.OmegaRankin

/-!
# Elementary bounds for the squarefree world (stage 2)

* `factorial_om_le`, `two_pow_om_le`: for squarefree `s ≥ 1`, `(ω s)! ≤ s` and `2^{ω s} ≤ s`.
* `card_divisors_sqf`: a squarefree `s` has at most `2^{ω s}` divisors.
* `count_sqf_ge`: `X ≤ 4 · #{s ∈ (0, X] : s squarefree} + 4`; hence `e_le`: `e M ≤ 4 M + 4`.
* `Mx N = max_{n ≤ N} a n`; `le_Mx_sq`: `N ≤ (Mx N)^2` (pair injectivity).
* `occ_le_pred`: `occ N d ≤ 1 + #{v ∈ [1, Mx N] : d ≤ W A (ω (e v))}` under the conclusion of
  `sqf_theoremA` (distinct occurrences of `d` have distinct predecessor values).
-/

namespace FactorCounting.Sqf

open Finset

lemma factorial_card_le_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : P.card.factorial ≤ ∏ p ∈ P, p := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert m P hlt ih =>
    have hmP : m ∉ P := fun h => lt_irrefl m (hlt m h)
    rw [card_insert_of_notMem hmP, prod_insert hmP, Nat.factorial_succ]
    have ih' := ih (fun p hp => hP p (mem_insert_of_mem hp))
    have hm2 : 2 ≤ m := (hP m (mem_insert_self m P)).two_le
    -- P ⊆ [2, m), so |P| + 1 ≤ m
    have hsub : P ⊆ Ico 2 m := by
      intro p hp
      rw [mem_Ico]
      exact ⟨(hP p (mem_insert_of_mem hp)).two_le, hlt p hp⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have : P.card + 1 ≤ m := by omega
    exact Nat.mul_le_mul this ih'

lemma factorial_om_le {s : ℕ} (hs : Squarefree s) : (om s).factorial ≤ s := by
  have := factorial_card_le_prod s.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rwa [Nat.prod_primeFactors_of_squarefree hs] at this

lemma two_pow_om_le {s : ℕ} (hs : Squarefree s) : 2 ^ om s ≤ s := by
  have h : 2 ^ s.primeFactors.card ≤ ∏ p ∈ s.primeFactors, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  unfold om
  rwa [Nat.prod_primeFactors_of_squarefree hs] at h

lemma card_divisors_sqf {s : ℕ} (hs : Squarefree s) : s.divisors.card ≤ 2 ^ om s := by
  classical
  have hcover : s.divisors ⊆ (range (om s + 1)).biUnion (fun j => s.divisors.filter (fun d => om d = j)) := by
    intro d hd
    rw [mem_biUnion]
    refine ⟨om d, ?_, by simp [hd]⟩
    rw [mem_range, Nat.lt_succ_iff]
    exact card_le_card (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hs.ne_zero)
  calc s.divisors.card ≤ ∑ j ∈ range (om s + 1), (s.divisors.filter (fun d => om d = j)).card :=
        (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ j ∈ range (om s + 1), (om s).choose j := sum_le_sum fun j _ => card_divisors_omega_le hs j
    _ = 2 ^ om s := Nat.sum_range_choose (om s)

/-! ### Squarefree numbers have density at least 1/4 -/

lemma odd_sq_sum (J : ℕ) : ∑ j ∈ range J, (1 : ℝ) / ((2 * j + 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 - 1 / (2 * (2 * J + 1)) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have key : (1 : ℝ) / ((2 * J + 3 : ℕ) : ℝ) ^ 2 ≤
        1 / (2 * (2 * J + 1)) - 1 / (2 * (2 * ((J + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at ih key ⊢
    linarith

theorem count_sqf_ge (X : ℕ) : (X : ℝ) ≤ 4 * (((Ioc 0 X).filter Squarefree).card : ℝ) + 4 := by
  classical
  set G := (Ioc 0 X).filter Squarefree
  set B := (Ioc 0 X).filter (fun s => ¬ Squarefree s)
  have hsplit : (X : ℝ) = G.card + B.card := by
    have := card_filter_add_card_filter_not (s := Ioc 0 X) Squarefree
    rw [Nat.card_Ioc, Nat.sub_zero] at this
    have h2 : G.card + B.card = X := this
    exact_mod_cast h2.symm
  -- non-squarefree numbers are multiples of 4 or of m² with m = 2j+3
  have hcover : B ⊆ (Ioc 0 X).filter (fun s => 4 ∣ s) ∪
      (range X).biUnion (fun j => (Ioc 0 X).filter (fun s => (2 * j + 3) ^ 2 ∣ s)) := by
    intro s hs
    simp only [B, mem_filter, mem_Ioc] at hs
    obtain ⟨⟨hs0, hsX⟩, hns⟩ := hs
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hpp⟩ := hns
    rw [mem_union]
    rcases hp.eq_two_or_odd' with rfl | hodd
    · left; simp only [mem_filter, mem_Ioc]; exact ⟨⟨hs0, hsX⟩, by simpa using hpp⟩
    · right
      obtain ⟨j', hj'⟩ := hodd
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      refine mem_biUnion.mpr ⟨j' - 1, ?_, ?_⟩
      · rw [mem_range]
        have h1 := Nat.le_of_dvd hs0 hpp
        have h2 : p ≤ p * p := Nat.le_mul_self p
        omega
      · simp only [mem_filter, mem_Ioc]
        refine ⟨⟨hs0, hsX⟩, ?_⟩
        have : 2 * (j' - 1) + 3 = p := by omega
        rw [this, pow_two]; exact hpp
  have hB : (B.card : ℝ) ≤ X / 4 + ∑ j ∈ range X, (X : ℝ) / ((2 * j + 3 : ℕ) : ℝ) ^ 2 := by
    have h1 := (card_le_card hcover).trans (card_union_le _ _)
    have h2 := card_biUnion_le (s := range X) (t := fun j => (Ioc 0 X).filter (fun s => (2 * j + 3) ^ 2 ∣ s))
    have h3 : (B.card : ℝ) ≤ (((Ioc 0 X).filter (fun s => 4 ∣ s)).card : ℝ) +
        ∑ j ∈ range X, (((Ioc 0 X).filter (fun s => (2 * j + 3) ^ 2 ∣ s)).card : ℝ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    refine h3.trans (add_le_add ?_ (sum_le_sum fun j _ => ?_))
    · rw [Nat.Ioc_filter_dvd_card_eq_div]
      exact_mod_cast Nat.cast_div_le
    · rw [Nat.Ioc_filter_dvd_card_eq_div]
      calc (((X / (2 * j + 3) ^ 2 : ℕ)) : ℝ) ≤ (X : ℝ) / (((2 * j + 3) ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = (X : ℝ) / ((2 * j + 3 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  have hsum : ∑ j ∈ range X, (X : ℝ) / ((2 * j + 3 : ℕ) : ℝ) ^ 2 ≤ X / 2 := by
    have := odd_sq_sum X
    have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have h1 : ∑ j ∈ range X, (X : ℝ) / ((2 * j + 3 : ℕ) : ℝ) ^ 2 =
        X * ∑ j ∈ range X, (1 : ℝ) / ((2 * j + 3 : ℕ) : ℝ) ^ 2 := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    have h2 : (0 : ℝ) ≤ 1 / (2 * (2 * X + 1)) := by positivity
    rw [h1]; nlinarith
  linarith

theorem e_le (M : ℕ) (hM : 1 ≤ M) : e M ≤ 4 * M + 4 := by
  have hc := card_filter_e (fun _ => True) hM
  simp only [and_true] at hc
  have h1 : ((Icc 1 M).filter (fun _ => True)).card = M := by simp
  rw [h1] at hc
  have hIcc : Icc 1 (e M) = Ioc 0 (e M) := by ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc] at hc
  have := count_sqf_ge (e M)
  rw [← hc] at this
  have : (e M : ℝ) ≤ 4 * M + 4 := this
  exact_mod_cast this

/-! ### Maximum and pair injectivity -/

/-- `Mx N = max_{n ≤ N} a n`. -/
noncomputable def Mx (N : ℕ) : ℕ := (range (N + 1)).sup a

lemma le_Mx {n N : ℕ} (h : n ≤ N) : a n ≤ Mx N :=
  le_sup (f := a) (mem_range.mpr (by omega))

lemma exists_eq_Mx (N : ℕ) : ∃ j ≤ N, a j = Mx N := by
  obtain ⟨j, hj, h⟩ := exists_mem_eq_sup (range (N + 1)) ⟨0, by simp⟩ a
  exact ⟨j, by rw [mem_range] at hj; omega, h.symm⟩

lemma pair_inj {m n : ℕ} (h1 : a m = a n) (h2 : a (m + 1) = a (n + 1)) : m = n :=
  RW.class_pair_injective (ρ := sq) (g := id) (by simp only [id, Prod.mk.injEq]; exact ⟨h1, h2⟩)

theorem le_Mx_sq (N : ℕ) : N ≤ Mx N ^ 2 := by
  classical
  have hinj : Set.InjOn (fun n => (a n, a (n + 1))) (range N : Set ℕ) := by
    intro m _ n _ h
    simp only [Prod.mk.injEq] at h
    exact pair_inj h.1 h.2
  have hmaps : ∀ n ∈ range N, (a n, a (n + 1)) ∈ Icc 1 (Mx N) ×ˢ Icc 1 (Mx N) := by
    intro n hn
    rw [mem_range] at hn
    simp only [mem_product, mem_Icc]
    exact ⟨⟨a_pos n, le_Mx (by omega)⟩, ⟨a_pos _, le_Mx (by omega)⟩⟩
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_range, card_product, Nat.card_Icc] at this
  rw [pow_two]; simpa using this

/-- Distinct occurrences of `d` have distinct predecessor values. -/
theorem occ_le_pred {A : ℕ} (hW : ∀ v, 1 ≤ v → ∀ n, cnt n v ≤ W A (om (e v))) (N d : ℕ) :
    occ N d ≤ 1 + ((Icc 1 (Mx N)).filter (fun v => d ≤ W A (om (e v)))).card := by
  classical
  rw [occ_def]
  have hsplit : (range (N + 1)).filter (fun j => a j = d) ⊆
      insert 0 ((range (N + 1)).filter (fun j => a j = d ∧ 1 ≤ j)) := by
    intro j hj
    rw [mem_filter] at hj
    rw [mem_insert, mem_filter]
    rcases Nat.eq_zero_or_pos j with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hj.1, hj.2, h⟩
  refine (card_le_card hsplit).trans ((card_insert_le _ _).trans ?_)
  rw [add_comm]
  apply Nat.add_le_add_left
  refine card_le_card_of_injOn (fun j => a (j - 1)) ?_ ?_
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨hjN, hjd, hj1⟩ := hj
    simp only [mem_coe, mem_filter, mem_Icc]
    refine ⟨⟨a_pos _, le_Mx (by omega)⟩, ?_⟩
    have hs := a_succ (j - 1)
    rw [show j - 1 + 1 = j by omega, hjd] at hs
    rw [hs]
    exact hW _ (a_pos _) _
  · intro x hx y hy hxy
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
    have h2 : a (x - 1 + 1) = a (y - 1 + 1) := by
      rw [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega, hx.2.1, hy.2.1]
    have := pair_inj hxy h2
    omega

end FactorCounting.Sqf
