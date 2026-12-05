import Mathlib

/-!
# Rankin / Euler-product inequality (notes/04 §28, L4(b))

For a finite set `P` of primes, each `> z ≥ 0`, and any finite set `S` of positive integers all of whose
prime factors lie in `P`:
  `∑ d ∈ S, z ^ Ω d / d ≤ ∏ p ∈ P, p / (p - z)`.
Proof by induction on `P`, splitting `d = p ^ v * e` with `e` coprime to `p`.
-/

namespace FactorCounting.NT

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The weight `z ^ Ω d / d`. -/
noncomputable def rw' (z : ℝ) (d : ℕ) : ℝ := z ^ (Ω d) / (d : ℝ)

lemma rw'_nonneg {z : ℝ} (hz : 0 ≤ z) (d : ℕ) : 0 ≤ rw' z d := by
  unfold rw'; positivity

lemma rw'_split {z : ℝ} {p v e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    rw' z (p ^ v * e) = (z / p) ^ v * rw' z e := by
  unfold rw'
  have hpv : p ^ v ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [cardFactors_mul hpv he, cardFactors_apply_prime_pow hp, pow_add, div_pow]
  push_cast
  field_simp

theorem rankin {z : ℝ} (hz : 0 ≤ z) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z < p) :
    ∀ S : Finset ℕ, (∀ d ∈ S, d ≠ 0 ∧ ∀ q, q.Prime → q ∣ d → q ∈ P) →
      ∑ d ∈ S, rw' z d ≤ ∏ p ∈ P, ((p : ℝ) / (p - z)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro S hS
    simp only [Finset.prod_empty]
    have hsub : S ⊆ {1} := by
      intro d hd
      obtain ⟨hd0, hq⟩ := hS d hd
      rw [Finset.mem_singleton]
      by_contra h1
      obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd h1
      exact absurd (hq q hq1 hq2) (Finset.notMem_empty q)
    calc ∑ d ∈ S, rw' z d ≤ ∑ d ∈ ({1} : Finset ℕ), rw' z d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => rw'_nonneg hz d)
      _ = 1 := by simp [rw']
  | insert p P hpP ih =>
    intro S hS
    have hp := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime ∧ z < q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
    have hr0 : 0 ≤ z / p := div_nonneg hz hpos.le
    have hr1 : z / p < 1 := (div_lt_one hpos).mpr hp.2
    set M := ∏ q ∈ P, ((q : ℝ) / (q - z)) with hM
    have hM0 : 0 ≤ M := Finset.prod_nonneg fun q hq => by
      have := hP' q hq
      have : (0:ℝ) < q - z := by linarith [this.2]
      exact div_nonneg (by positivity) this.le
    -- valuation map
    let g : ℕ → ℕ := fun d => d.factorization p
    let V := S.image g
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := V) (g := g)
      (fun d hd => Finset.mem_image_of_mem g hd)]
    -- bound each fiber
    have hfib : ∀ v ∈ V, ∑ d ∈ S with g d = v, rw' z d ≤ (z / p) ^ v * M := by
      intro v _
      set T := S.filter (fun d => g d = v)
      let c : ℕ → ℕ := fun d => d / p ^ v
      have hcT : ∀ d ∈ T, d = p ^ v * c d := by
        intro d hd
        have hgd : g d = v := (Finset.mem_filter.mp hd).2
        have := Nat.ordProj_mul_ordCompl_eq_self d p
        simp only [g] at hgd
        rw [hgd] at this
        exact this.symm
      have hinj : Set.InjOn c T := by
        intro a ha b hb hab
        rw [hcT a ha, hcT b hb]
        simp only [c] at hab ⊢
        rw [hab]
      have hc0 : ∀ d ∈ T, c d ≠ 0 := by
        intro d hd h0
        have := hcT d hd
        rw [h0, mul_zero] at this
        exact (hS d (Finset.mem_filter.mp hd).1).1 this
      calc ∑ d ∈ T, rw' z d = ∑ d ∈ T, (z / p) ^ v * rw' z (c d) := by
            apply Finset.sum_congr rfl
            intro d hd
            conv_lhs => rw [hcT d hd]
            exact rw'_split hp.1 (hc0 d hd)
        _ = (z / p) ^ v * ∑ e ∈ T.image c, rw' z e := by
            rw [Finset.mul_sum, Finset.sum_image hinj]
        _ ≤ (z / p) ^ v * M := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 _)
            apply ih hP'
            intro e he
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
            refine ⟨hc0 d hd, fun q hq hqd => ?_⟩
            have hdS := (Finset.mem_filter.mp hd).1
            have hd0 := (hS d hdS).1
            have hqd' : q ∣ d := by
              rw [hcT d hd]; exact Dvd.dvd.mul_left hqd _
            rcases Finset.mem_insert.mp ((hS d hdS).2 q hq hqd') with h | h
            · exfalso
              subst h
              have hgd : g d = v := (Finset.mem_filter.mp hd).2
              have hcop := Nat.coprime_ordCompl hp.1 hd0
              simp only [g] at hgd
              rw [hgd] at hcop
              exact hp.1.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop hqd)
            · exact h
    calc ∑ v ∈ V, ∑ d ∈ S with g d = v, rw' z d ≤ ∑ v ∈ V, (z / p) ^ v * M :=
          Finset.sum_le_sum hfib
      _ ≤ ∑ v ∈ Finset.range (V.sup id + 1), (z / p) ^ v * M := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v hv
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hv))
          · intro _ _ _; exact mul_nonneg (pow_nonneg hr0 _) hM0
      _ = (∑ v ∈ Finset.range (V.sup id + 1), (z / p) ^ v) * M := by rw [Finset.sum_mul]
      _ ≤ (1 - z / p)⁻¹ * M := by
          apply mul_le_mul_of_nonneg_right _ hM0
          have h1 : ∑ v ∈ Finset.range (V.sup id + 1), (z / p) ^ v ≤ (z / p) ^ 0 / (1 - z / p) := by
            rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hr0 hr1
          rw [pow_zero, one_div] at h1
          exact h1
      _ = ∏ q ∈ insert p P, ((q : ℝ) / (q - z)) := by
          rw [Finset.prod_insert hpP, hM]
          congr 1
          have : (p : ℝ) - z ≠ 0 := by linarith [hp.2]
          field_simp

end FactorCounting.NT
