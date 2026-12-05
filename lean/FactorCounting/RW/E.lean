import FactorCounting.RW.Gen

/-!
# Theorem E in the relation world (port of ClassE.lean)

Same as `SmallMass.smallMass`, with classes in place of values; in (II) `d = 1` is allowed.
-/

set_option linter.unusedSectionVars false

namespace FactorCounting.RW

open FactorCounting.Gen (DivMap)

open Finset

variable {ρ : ℕ → ℕ → Prop} [DecidableRel ρ] [IsDivRel ρ] {g : ℕ → ℕ}

/-- Pair injectivity for terms: `(c n, c (n+1))` are pairwise distinct. -/
theorem term_pair_injective : Function.Injective (fun n => (c ρ g n, c ρ g (n + 1))) := by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  apply class_pair_injective (ρ := ρ) (g := g)
  simp only [Prod.mk.injEq]
  exact ⟨by rw [hab.1], hab.2⟩

theorem cl_smallMass (hg : DivMap g) {N V Hh D τm : ℕ}
    (hτ : ∀ n ≤ N, (c ρ g n).divisors.card ≤ τm) (hV : τm * Hh ≤ V) (hD : 1 ≤ D)
    (hbig : 2 * (((N + 1) / (Hh + 1)) * ((N + 1) / D + 1)) ^ 2 + 2 ≤ N) :
    N ≤ 4 * ((range (N + 1)).filter (fun n => c ρ g n ≤ V)).card ∨ ∃ d < D, Hh < cocc ρ g N d := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hI, hII⟩ := hcon
  set small := ((range (N + 1)).filter (fun n => c ρ g n ≤ V)).card
  -- B: times n < N whose successor exceeds V
  set B := (range N).filter (fun n => V < c ρ g (n + 1))
  have hBc : ((range N).filter (fun n => ¬ V < c ρ g (n + 1))).card ≤ small := by
    refine card_le_card_of_injOn (fun n => n + 1) (fun n hn => ?_) (fun a _ b _ h => by simpa using h)
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, not_lt] at hn
    simp only [mem_coe, mem_filter, mem_range]
    exact ⟨by omega, hn.2⟩
  -- heavy values
  set Hv := (range (N + 2)).filter (fun d => Hh < cocc ρ g N d)
  have hHv : Hv.card * (Hh + 1) ≤ N + 1 := by
    have h1 : Hv.card * (Hh + 1) ≤ ∑ d ∈ Hv, cocc ρ g N d := by
      rw [card_eq_sum_ones, sum_mul, one_mul]
      apply sum_le_sum; intro d hd; simp only [Hv, mem_filter] at hd; omega
    have h2 : ∑ d ∈ Hv, cocc ρ g N d ≤ N + 1 := by
      unfold cocc
      rw [← card_biUnion]
      · refine (card_le_card ?_).trans (by simp : (range (N + 1)).card ≤ N + 1)
        intro j hj
        simp only [mem_biUnion, mem_filter] at hj
        obtain ⟨_, _, hj, _⟩ := hj; exact hj
      · intro a _ b _ hab
        simp only [Function.onFun]
        rw [disjoint_filter]; intro j _ h1 h2; exact hab (h1.symm.trans h2)
    omega
  have hHvc : Hv.card ≤ (N + 1) / (Hh + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hHv
  -- every c ρ g n with n ∈ B lies in H'
  set kmax := (N + 1) / D
  set H' := (Hv ×ˢ range (kmax + 1)).image (fun p => p.1 * p.2)
  have hH'c : H'.card ≤ ((N + 1) / (Hh + 1)) * (kmax + 1) := by
    refine card_image_le.trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ hHvc
  have hmemH' : ∀ n ∈ B, c ρ g n ∈ H' := by
    intro n hn
    simp only [B, mem_filter, mem_range] at hn
    obtain ⟨hnN, hlarge⟩ := hn
    -- some divisor of c ρ g n is heavy
    have hcls0 : g (c ρ g n) ≠ 0 := (Nat.pos_of_ne_zero (by have := hg.pos _ (c_pos (ρ := ρ) (g := g) n); omega)).ne'
    have hτcls : (g (c ρ g n)).divisors.card ≤ τm :=
      (Finset.card_le_card (Nat.divisors_subset_of_dvd (c_pos (ρ := ρ) (g := g) n).ne' (hg.dvd _ (c_pos (ρ := ρ) (g := g) n)))).trans
        (hτ n (by omega))
    have hex : ∃ d ∈ (g (c ρ g n)).divisors, Hh < cocc ρ g n d := by
      by_contra hno
      push Not at hno
      have : c ρ g (n + 1) ≤ τm * Hh := by
        rw [c_succ]
        refine (Dg_le_sum n hcls0).trans ?_
        calc ∑ d ∈ (g (c ρ g n)).divisors, cocc ρ g n d ≤ ∑ _d ∈ (g (c ρ g n)).divisors, Hh :=
              sum_le_sum hno
          _ = (g (c ρ g n)).divisors.card * Hh := by rw [sum_const, smul_eq_mul]
          _ ≤ τm * Hh := Nat.mul_le_mul_right _ hτcls
      omega
    obtain ⟨d, hd, hocc⟩ := hex
    have hdv : d ∣ c ρ g n := (Nat.dvd_of_mem_divisors hd).trans (hg.dvd _ (c_pos (ρ := ρ) (g := g) n))
    have hFn := c_pos (ρ := ρ) (g := g) n
    have hFle := c_le (ρ := ρ) (g := g) n
    have hoccN : Hh < cocc ρ g N d := by
      have := cocc_split (ρ := ρ) (g := g) d (show n ≤ N by omega); omega
    have hdD : D ≤ d := by
      by_contra hlt; push Not at hlt; have := hII d hlt; omega
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdv hFn
    have hdN : d < N + 2 := by have := Nat.le_of_dvd hFn hdv; omega
    obtain ⟨k, hk⟩ := hdv
    have hkle : k ≤ kmax := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc k * D ≤ k * d := Nat.mul_le_mul_left _ hdD
        _ = c ρ g n := by rw [hk, mul_comm]
        _ ≤ N + 1 := by omega
    exact mem_image.mpr ⟨(d, k), mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hdN, hoccN⟩,
      mem_range.mpr (by omega)⟩, hk.symm⟩
  -- B2: n with n, n+1 ∈ B
  set B2 := (range (N - 1)).filter (fun n => n ∈ B ∧ n + 1 ∈ B)
  have hB2 : B2.card ≤ H'.card ^ 2 := by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun n => (c ρ g n, c ρ g (n + 1))) (fun n hn => ?_)
      (fun a _ b _ h => term_pair_injective h)
    simp only [B2, coe_filter, mem_range, Set.mem_ofPred_eq] at hn
    exact mem_product.mpr ⟨hmemH' n hn.2.1, hmemH' (n + 1) hn.2.2⟩
  have hB2low : N - 1 ≤ B2.card + 2 * small := by
    have hsub : range (N - 1) ⊆ B2 ∪ ((range N).filter (fun n => ¬ V < c ρ g (n + 1)) ∪
        ((range N).filter (fun n => ¬ V < c ρ g (n + 1))).image (fun n => n - 1)) := by
      intro n hn
      rw [mem_range] at hn
      simp only [mem_union, B2, mem_filter, mem_range, B, mem_image]
      by_cases h1 : V < c ρ g (n + 1)
      · by_cases h2 : V < c ρ g (n + 1 + 1)
        · left; exact ⟨hn, ⟨by omega, h1⟩, ⟨by omega, h2⟩⟩
        · right; right; exact ⟨n + 1, ⟨by omega, h2⟩, by omega⟩
      · right; left; exact ⟨by omega, h1⟩
    have := card_le_card hsub
    have h1 := card_union_le B2 ((range N).filter (fun n => ¬ V < c ρ g (n + 1)) ∪
        ((range N).filter (fun n => ¬ V < c ρ g (n + 1))).image (fun n => n - 1))
    have h2 := card_union_le ((range N).filter (fun n => ¬ V < c ρ g (n + 1)))
        (((range N).filter (fun n => ¬ V < c ρ g (n + 1))).image (fun n => n - 1))
    have h3 : (((range N).filter (fun n => ¬ V < c ρ g (n + 1))).image (fun n => n - 1)).card ≤
        ((range N).filter (fun n => ¬ V < c ρ g (n + 1))).card := card_image_le
    simp only [card_range] at this
    omega
  have hsq : H'.card ^ 2 ≤ (((N + 1) / (Hh + 1)) * (kmax + 1)) ^ 2 := Nat.pow_le_pow_left hH'c 2
  omega

end FactorCounting.RW
