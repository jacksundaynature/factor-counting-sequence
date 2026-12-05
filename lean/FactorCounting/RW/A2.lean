import FactorCounting.RW.A
import FactorCounting.MainOfF

/-!
# Theorem A in class form, part 2 (notes/08b Lemma 2.4, Corollary 2.5), under NoRec

* `cl_occ_pow` (Lemma 2.4): `cocc N v ≤ C₀ (2 J τ(v))^{Ω(v)}` for all `v ≥ 2`, `N`.
* `cl_succ_le` (Cor. 2.5(a)): if `Ω(g(c n)) < k` then `c(n+1) ≤ (T₁+1) + 2^k · C₀ (2J 2^k)^k`.
* `cl_count_small` (Cor. 2.5(b)): `#{m ≤ M : c m ≤ V} ≤ (T₁+1) + V · C₀ (2JV)^{log₂ V}`.
All constants depend on `g` only, not on `N` or `M`.
-/

set_option linter.unusedSectionVars false

namespace FactorCounting.RW

open FactorCounting.Gen (DivMap)

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

variable {ρ : ℕ → ℕ → Prop} [DecidableRel ρ] [IsDivRel ρ] {g : ℕ → ℕ}

lemma Ecl_le_sum (hg : DivMap g) (N v : ℕ) (hv : v ≠ 0) :
    Ecl ρ g N v ≤ ∑ d ∈ v.divisors.filter (fun d => 1 < d ∧ d < v), cocc ρ g N d := by
  unfold Ecl cocc
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => g (c ρ g j))
    (t := v.divisors.filter (fun d => 1 < d ∧ d < v))]
  · apply Finset.sum_le_sum
    intro d _
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1.1, hj.2⟩
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨_, hd, hne, h1⟩ := hj
    have hpos := cl_pos (ρ := ρ) hg j
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨IsDivRel.dvd (ρ := ρ) hd, hv⟩, by omega, lt_of_le_of_ne (Nat.le_of_dvd (by omega) (IsDivRel.dvd (ρ := ρ) hd)) hne⟩

/-- Class 1 is visited at most `T₁ + 1` times. -/
lemma cocc_one_le {T₁ : ℕ} (hT₁ : ∀ n > T₁, g (c ρ g n) ≠ 1) (N : ℕ) : cocc ρ g N 1 ≤ T₁ + 1 := by
  unfold cocc
  calc ((Finset.range (N + 1)).filter (fun j => g (c ρ g j) = 1)).card
      ≤ (Finset.range (T₁ + 1)).card := by
        apply Finset.card_le_card; intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        by_contra hc; exact hT₁ j (by omega) hj.2
    _ = T₁ + 1 := Finset.card_range _

/-- **Lemma 2.4.** -/
theorem cl_occ_pow (hg : DivMap g) (h : NoRec ρ g) :
    ∃ J C₀ T₁, 1 ≤ J ∧ 1 ≤ C₀ ∧ (∀ n > T₁, g (c ρ g n) ≠ 1) ∧ T₁ + 1 ≤ C₀ ∧
      ∀ v, 2 ≤ v → ∀ N, cocc ρ g N v ≤ C₀ * (2 * J * v.divisors.card) ^ (Ω v) := by
  obtain ⟨P, T₁, hP2, hT₁, hrec⟩ := cl_occ_le_mul hg h
  refine ⟨P, T₁ + 2, T₁, by omega, by omega, hT₁, by omega, fun v => ?_⟩
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv N
  set J := P
  set C₀ := T₁ + 2
  set t := v.divisors.card
  set k := Ω v
  have ht : 1 ≤ t := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hk : 1 ≤ k := cardFactors_pos_iff_one_lt.mpr (by omega)
  have hterm : ∀ d ∈ v.divisors.filter (fun d => 1 < d ∧ d < v),
      cocc ρ g N d ≤ C₀ * (2 * J * t) ^ (k - 1) := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdv, _⟩, h1, h2⟩ := hd
    have hrec' := ih d h2 (by omega) N
    have hΩ : Ω d ≤ k - 1 := by
      have := cardFactors_lt_of_dvd (by omega) hdv (by omega); omega
    have hτ : d.divisors.card ≤ t := card_divisors_mono (by omega) hdv
    calc cocc ρ g N d ≤ C₀ * (2 * J * d.divisors.card) ^ (Ω d) := hrec'
      _ ≤ C₀ * (2 * J * t) ^ (Ω d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by gcongr) _)
      _ ≤ C₀ * (2 * J * t) ^ (k - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hΩ)
  set B := (2 * J * t) ^ (k - 1)
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by positivity)
  have hE : Ecl ρ g N v ≤ t * (C₀ * B) := by
    refine (Ecl_le_sum hg N v (by omega)).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  have hmain := hrec v N
  have hpow : (2 * J * t) ^ k = 2 * J * t * B := by
    simp only [B]; rw [← pow_succ']; congr 1; omega
  -- cocc ≤ (T₁+1) + (J-1)(1+E) ≤ J (C₀ + E) ≤ J C₀ (1 + t B) ≤ C₀ · 2 J t B
  have h1 : cocc ρ g N v ≤ J * (C₀ + Ecl ρ g N v) := by
    have : (J - 1) * (1 + Ecl ρ g N v) ≤ J * (1 + Ecl ρ g N v) := Nat.mul_le_mul_right _ (by omega)
    have e : J * (C₀ + Ecl ρ g N v) = J * (T₁ + 1) + J * (1 + Ecl ρ g N v) := by simp only [C₀]; ring
    have : T₁ + 1 ≤ J * (T₁ + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2 : J * (C₀ + Ecl ρ g N v) ≤ J * (C₀ + t * (C₀ * B)) := Nat.mul_le_mul_left _ (by omega)
  have h3 : J * (C₀ + t * (C₀ * B)) ≤ C₀ * (2 * J * t * B) := by
    have htB : 1 ≤ t * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : J * (C₀ + t * (C₀ * B)) = J * C₀ * (1 + t * B) := by ring
    have e2 : C₀ * (2 * J * t * B) = J * C₀ * (2 * (t * B)) := by ring
    rw [e1, e2]; exact Nat.mul_le_mul_left _ (by omega)
  rw [hpow]
  exact h1.trans (h2.trans h3)

/-- **Corollary 2.5(a).** -/
theorem cl_succ_le {J C₀ T₁ : ℕ} (hT₁ : ∀ n > T₁, g (c ρ g n) ≠ 1) (hJ : 1 ≤ J)
    (hocc : ∀ v, 2 ≤ v → ∀ N, cocc ρ g N v ≤ C₀ * (2 * J * v.divisors.card) ^ (Ω v))
    {n k : ℕ} (hk : Ω (g (c ρ g n)) < k) (hpos : 1 ≤ g (c ρ g n)) :
    c ρ g (n + 1) ≤ (T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k) := by
  set s := g (c ρ g n)
  have hs0 : s ≠ 0 := by omega
  rw [c_succ]
  refine (Dg_le_sum n hs0).trans ?_
  rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr hs0)]
  have h1 := cocc_one_le hT₁ n
  have hτ : s.divisors.card ≤ 2 ^ k :=
    (card_divisors_le_two_pow_cardFactors hs0).trans (Nat.pow_le_pow_right (by norm_num) hk.le)
  have hb1 : 1 ≤ 2 * J * 2 ^ k := by have := Nat.one_le_two_pow (n := k); nlinarith
  have hterm : ∀ d ∈ s.divisors.erase 1, cocc ρ g n d ≤ C₀ * (2 * J * 2 ^ k) ^ k := by
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hd1, hds, _⟩ := hd
    have hd2 : 2 ≤ d := by have := Nat.pos_of_dvd_of_pos hds (by omega); omega
    refine (hocc d hd2 n).trans (Nat.mul_le_mul_left _ ?_)
    calc (2 * J * d.divisors.card) ^ (Ω d) ≤ (2 * J * 2 ^ k) ^ (Ω d) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ((card_divisors_mono hs0 hds).trans hτ)) _
      _ ≤ (2 * J * 2 ^ k) ^ k := by
          apply Nat.pow_le_pow_right hb1
          rcases eq_or_ne d s with rfl | hne
          · exact hk.le
          · exact ((cardFactors_lt_of_dvd hs0 hds hne).trans hk).le
  have := Finset.sum_le_sum hterm
  rw [Finset.sum_const, smul_eq_mul] at this
  have hc : (s.divisors.erase 1).card ≤ 2 ^ k := Finset.card_erase_le.trans hτ
  have := Nat.mul_le_mul_right (C₀ * (2 * J * 2 ^ k) ^ k) hc
  omega

/-- **Corollary 2.5(b).** -/
theorem cl_count_small (hg : DivMap g) {J C₀ T₁ : ℕ} (hT₁ : ∀ n > T₁, g (c ρ g n) ≠ 1) (hJ : 1 ≤ J)
    (hocc : ∀ v, 2 ≤ v → ∀ N, cocc ρ g N v ≤ C₀ * (2 * J * v.divisors.card) ^ (Ω v)) (M V : ℕ) :
    ((Finset.range (M + 1)).filter (fun m => c ρ g m ≤ V)).card ≤
      (T₁ + 1) + V * (C₀ * (2 * J * V) ^ (Nat.log 2 V)) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun m => g (c ρ g m)) (t := Finset.range (V + 1))]
  · have hfib : ∀ s ∈ Finset.range (V + 1),
        (((Finset.range (M + 1)).filter (fun m => c ρ g m ≤ V)).filter
          (fun m => g (c ρ g m) = s)).card ≤ cocc ρ g M s := by
      intro s _
      unfold cocc
      apply Finset.card_le_card
      intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1.1, hm.2⟩
    refine (Finset.sum_le_sum hfib).trans ?_
    have hb : ∀ s ∈ Finset.range (V + 1), cocc ρ g M s ≤
        (if s < 2 then (if s = 1 then T₁ + 1 else 0) else C₀ * (2 * J * V) ^ (Nat.log 2 V)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      split_ifs with h2 h1
      · subst h1; exact cocc_one_le hT₁ M
      · have hs0 : s = 0 := by omega
        subst hs0
        unfold cocc
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj; have := cl_pos (ρ := ρ) hg j; omega
      · have hs2 : 2 ≤ s := by omega
        refine (hocc s hs2 M).trans (Nat.mul_le_mul_left _ ?_)
        have hτ : s.divisors.card ≤ V := (Nat.card_divisors_le_self s).trans (by omega)
        have hΩ : Ω s ≤ Nat.log 2 V :=
          (cardFactors_le_log (by omega)).trans (Nat.log_mono_right (by omega))
        have hV1 : 1 ≤ V := by omega
        have hbase : 1 ≤ 2 * J * V := by nlinarith
        calc (2 * J * s.divisors.card) ^ (Ω s) ≤ (2 * J * V) ^ (Ω s) :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hτ) _
          _ ≤ (2 * J * V) ^ (Nat.log 2 V) := Nat.pow_le_pow_right hbase hΩ
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul]
    have hc1 : ((Finset.range (V + 1)).filter (fun s => s < 2) |>.filter (fun s => s = 1)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb; omega
    have hc2 : ((Finset.range (V + 1)).filter (fun s => ¬ s < 2)).card ≤ V := by
      calc ((Finset.range (V + 1)).filter (fun s => ¬ s < 2)).card
          ≤ (Finset.Ico 2 (V + 1)).card := by
            apply Finset.card_le_card; intro s hs
            simp only [Finset.mem_filter, Finset.mem_range] at hs
            simp only [Finset.mem_Ico]; omega
        _ ≤ V := by simp
    have := Nat.mul_le_mul_right (C₀ * (2 * J * V) ^ (Nat.log 2 V)) hc2
    have := Nat.mul_le_mul_right (T₁ + 1) hc1
    omega
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hm
    simp only [Finset.mem_coe, Finset.mem_range]
    have := cl_le hg (c_pos (ρ := ρ) (g := g) m)
    omega

end FactorCounting.RW
