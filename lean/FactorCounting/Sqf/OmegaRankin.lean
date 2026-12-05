import FactorCounting.Sqf.Weight
import FactorCounting.NT.ChebyshevSum

/-!
# Squarefree numbers with many prime factors (replaces the fractional moment of notes/06 §6.1 (Mo))

* `esymm_le`: for `f ≥ 0`, `k! · Σ_{P ⊆ S, |P| = k} ∏_{p ∈ P} f p ≤ (Σ_{p ∈ S} f p)^k`
  (by `(k+1) e_{k+1} ≤ e_k e_1`).
* `count_omega_ge`: `#{s ∈ (0, X] : s squarefree, ω s ≥ k} ≤ X · L^k / k!` with `L = Σ_{p ≤ X prime} 1/p`.
  Each such `s` is a multiple of `∏ P` for some `k`-set `P` of its prime factors.
* `recip_primes_le`: `L ≤ 1/2 + 4 H(m)` when `X ≤ 2^m` (from `NT.recip_sum_le`).
-/

namespace FactorCounting.Sqf

open Finset

/-- `(k+1) e_{k+1} ≤ e_k e_1`. -/
lemma esymm_step (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ∑ P ∈ S.powersetCard (k + 1), ∏ p ∈ P, f p ≤
      (∑ Q ∈ S.powersetCard k, ∏ p ∈ Q, f p) * ∑ p ∈ S, f p := by
  classical
  -- left side as a sum over pairs (P, p ∈ P)
  have hL : ((k + 1 : ℕ) : ℝ) * ∑ P ∈ S.powersetCard (k + 1), ∏ p ∈ P, f p =
      ∑ x ∈ (S.powersetCard (k + 1)).sigma (fun P => P), f x.2 * ∏ q ∈ x.1.erase x.2, f q := by
    rw [sum_sigma, mul_sum]
    apply sum_congr rfl
    intro P hP
    have hc : P.card = k + 1 := (mem_powersetCard.mp hP).2
    have : ∀ p ∈ P, f p * ∏ q ∈ P.erase p, f q = ∏ q ∈ P, f q := fun p hp => mul_prod_erase P f hp
    rw [sum_congr rfl this, sum_const, hc, nsmul_eq_mul]
  -- right side as a sum over pairs (Q, p)
  have hR : (∑ Q ∈ S.powersetCard k, ∏ p ∈ Q, f p) * ∑ p ∈ S, f p =
      ∑ y ∈ S.powersetCard k ×ˢ S, f y.2 * ∏ q ∈ y.1, f q := by
    rw [sum_product, sum_mul]
    apply sum_congr rfl
    intro Q _
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hL, hR]
  set φ : (Σ _ : Finset ℕ, ℕ) → Finset ℕ × ℕ := fun x => (x.1.erase x.2, x.2)
  have hinj : Set.InjOn φ ((S.powersetCard (k + 1)).sigma (fun P => P) : Set (Σ _ : Finset ℕ, ℕ)) := by
    intro x hx y hy hxy
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hx hy
    simp only [φ, Prod.mk.injEq] at hxy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at hxy hx hy
    obtain ⟨h1, rfl⟩ := hxy
    have : x1 = y1 := by
      rw [← insert_erase hx.2, ← insert_erase hy.2, h1]
    subst this; rfl
  have hmaps : ∀ x ∈ (S.powersetCard (k + 1)).sigma (fun P => P), φ x ∈ S.powersetCard k ×ˢ S := by
    intro x hx
    rw [mem_sigma] at hx
    obtain ⟨hP, hp⟩ := hx
    rw [mem_powersetCard] at hP
    simp only [φ, mem_product, mem_powersetCard]
    refine ⟨⟨(erase_subset _ _).trans hP.1, ?_⟩, hP.1 hp⟩
    rw [card_erase_of_mem hp, hP.2]; rfl
  calc ∑ x ∈ (S.powersetCard (k + 1)).sigma (fun P => P), f x.2 * ∏ q ∈ x.1.erase x.2, f q
      = ∑ y ∈ ((S.powersetCard (k + 1)).sigma (fun P => P)).image φ, f y.2 * ∏ q ∈ y.1, f q := by
        rw [sum_image hinj]
    _ ≤ ∑ y ∈ S.powersetCard k ×ˢ S, f y.2 * ∏ q ∈ y.1, f q := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          exact hmaps x hx
        · intro y _ _
          exact mul_nonneg (hf _) (prod_nonneg fun q _ => hf q)

theorem esymm_le (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (k : ℕ) :
    (k.factorial : ℝ) * ∑ P ∈ S.powersetCard k, ∏ p ∈ P, f p ≤ (∑ p ∈ S, f p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := esymm_step S f hf k
    have hS : 0 ≤ ∑ p ∈ S, f p := sum_nonneg fun p _ => hf p
    calc ((k + 1).factorial : ℝ) * ∑ P ∈ S.powersetCard (k + 1), ∏ p ∈ P, f p
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ P ∈ S.powersetCard (k + 1), ∏ p ∈ P, f p) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (k.factorial : ℝ) * ((∑ Q ∈ S.powersetCard k, ∏ p ∈ Q, f p) * ∑ p ∈ S, f p) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((k.factorial : ℝ) * ∑ Q ∈ S.powersetCard k, ∏ p ∈ Q, f p) * ∑ p ∈ S, f p := by ring
      _ ≤ (∑ p ∈ S, f p) ^ k * ∑ p ∈ S, f p := mul_le_mul_of_nonneg_right ih hS
      _ = (∑ p ∈ S, f p) ^ (k + 1) := by ring

/-- The primes up to `X`. -/
def primesTo (X : ℕ) : Finset ℕ := (Ioc 0 X).filter Nat.Prime

theorem count_omega_ge (X k : ℕ) :
    ((((Ioc 0 X).filter (fun s => Squarefree s ∧ k ≤ om s)).card : ℕ) : ℝ) * k.factorial ≤
      X * (∑ p ∈ primesTo X, (1 : ℝ) / p) ^ k := by
  classical
  set A := (Ioc 0 X).filter (fun s => Squarefree s ∧ k ≤ om s)
  set F := (primesTo X).powersetCard k
  -- covering by multiples of ∏ P
  have hcover : A ⊆ F.biUnion (fun P => (Ioc 0 X).filter (fun s => (∏ p ∈ P, p) ∣ s)) := by
    intro s hs
    simp only [A, mem_filter, mem_Ioc] at hs
    obtain ⟨⟨hs0, hsX⟩, hsq, hk⟩ := hs
    obtain ⟨P, hPs, hPc⟩ := exists_subset_card_eq (s := s.primeFactors) hk
    rw [mem_biUnion]
    refine ⟨P, ?_, ?_⟩
    · rw [mem_powersetCard]
      refine ⟨fun p hp => ?_, hPc⟩
      have hp' := hPs hp
      rw [Nat.mem_primeFactors] at hp'
      simp only [primesTo, mem_filter, mem_Ioc]
      exact ⟨⟨hp'.1.pos, (Nat.le_of_dvd hs0 hp'.2.1).trans hsX⟩, hp'.1⟩
    · simp only [mem_filter, mem_Ioc]
      refine ⟨⟨hs0, hsX⟩, ?_⟩
      have := prod_dvd_prod_of_subset P s.primeFactors (fun p => p) hPs
      rwa [Nat.prod_primeFactors_of_squarefree hsq] at this
  have hcard : (A.card : ℝ) ≤ ∑ P ∈ F, (X : ℝ) * ∏ p ∈ P, (1 : ℝ) / p := by
    have h1 := card_le_card hcover
    have h2 := card_biUnion_le (s := F) (t := fun P => (Ioc 0 X).filter (fun s => (∏ p ∈ P, p) ∣ s))
    have h3 : (A.card : ℝ) ≤ ∑ P ∈ F, (((Ioc 0 X).filter (fun s => (∏ p ∈ P, p) ∣ s)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    refine h3.trans (sum_le_sum fun P hP => ?_)
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    have hpos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) := by
      apply prod_pos; intro p hp
      have := (mem_powersetCard.mp hP).1 hp
      simp only [primesTo, mem_filter] at this
      exact_mod_cast this.2.pos
    rw [prod_div_distrib, prod_const_one, ← div_eq_mul_one_div]
    calc ((X / ∏ p ∈ P, p : ℕ) : ℝ) ≤ (X : ℝ) / ((∏ p ∈ P, p : ℕ) : ℝ) := Nat.cast_div_le
      _ = (X : ℝ) / ∏ p ∈ P, (p : ℝ) := by push_cast; rfl
  have hes := esymm_le (primesTo X) (fun p => (1 : ℝ) / p) (fun p => by positivity) k
  calc (A.card : ℝ) * k.factorial ≤ (∑ P ∈ F, (X : ℝ) * ∏ p ∈ P, (1 : ℝ) / p) * k.factorial :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = X * ((k.factorial : ℝ) * ∑ P ∈ F, ∏ p ∈ P, (1 : ℝ) / p) := by rw [← mul_sum]; ring
    _ ≤ X * (∑ p ∈ primesTo X, (1 : ℝ) / p) ^ k := mul_le_mul_of_nonneg_left hes (by positivity)

/-- Reciprocal sum of the primes up to `X ≤ 2^m`. -/
theorem recip_primes_le {X m : ℕ} (hX : X ≤ 2 ^ m) :
    ∑ p ∈ primesTo X, (1 : ℝ) / p ≤ 1 / 2 + 4 * (harmonic m : ℝ) := by
  classical
  have hsub : primesTo X ⊆ insert 2 (NT.oddPrimes m) := by
    intro p hp
    simp only [primesTo, mem_filter, mem_Ioc] at hp
    rw [mem_insert]
    rcases Nat.eq_or_lt_of_le hp.2.two_le with h | h
    · exact Or.inl h.symm
    · right
      simp only [NT.oddPrimes, mem_filter, mem_Ioc]
      exact ⟨⟨h, hp.1.2.trans hX⟩, hp.2⟩
  calc ∑ p ∈ primesTo X, (1 : ℝ) / p ≤ ∑ p ∈ insert 2 (NT.oddPrimes m), (1 : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 : ℝ) / (2 : ℕ) + ∑ p ∈ NT.oddPrimes m, (1 : ℝ) / p := by
        rw [sum_insert]; simp [NT.oddPrimes]
    _ ≤ 1 / 2 + 4 * (harmonic m : ℝ) := by
        have := NT.recip_sum_le m
        push_cast; linarith

end FactorCounting.Sqf
