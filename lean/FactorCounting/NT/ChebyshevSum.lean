import Mathlib

/-!
# Chebyshev-strength bounds from `primorial ≤ 4 ^ n` (notes/04 §28, L4(a))

* `cheb_block`: `k * #{p prime : 2^k < p ≤ 2^(k+1)} ≤ 2^(k+2)`.
* `recip_sum_le`: `∑_{p prime, 2 < p ≤ 2^m} 1/p ≤ 4 * harmonic m`.
* `euler_prod_le`: `∏_{p prime, p ≤ 2^m} p/(p - 3/2) ≤ 4 * exp 12 * m ^ 12` for `m ≥ 1`.
-/

namespace FactorCounting.NT

/-- primes in the dyadic block `(2^k, 2^(k+1)]`. -/
def block (k : ℕ) : Finset ℕ := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime

theorem cheb_block (k : ℕ) : k * (block k).card ≤ 2 ^ (k + 2) := by
  have h1 : (2 ^ k) ^ (block k).card ≤ ∏ p ∈ block k, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => by
      simp only [block, Finset.mem_filter, Finset.mem_Ioc] at hp; omega)
  have h2 : ∏ p ∈ block k, p ≤ primorial (2 ^ (k + 1)) := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      simp only [block, Finset.mem_filter, Finset.mem_Ioc] at hp
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp.2⟩
    · intro p hp _
      simp only [Finset.mem_filter] at hp
      exact hp.2.one_lt.le
  have h3 := primorial_le_four_pow (2 ^ (k + 1))
  have h4 : (4 : ℕ) ^ 2 ^ (k + 1) = 2 ^ 2 ^ (k + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1; rw [pow_succ 2 (k+1)]; ring
  rw [← pow_mul] at h1
  have : 2 ^ (k * (block k).card) ≤ 2 ^ 2 ^ (k + 2) := by
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := h3
      _ = _ := h4
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

/-- every prime `p` with `2 < p ≤ 2^m` lies in `block (Nat.log 2 (p-1))`, with `1 ≤ log < m`. -/
lemma mem_block_log {p m : ℕ} (hp : p.Prime) (h2 : 2 < p) (hm : p ≤ 2 ^ m) :
    p ∈ block (Nat.log 2 (p - 1)) ∧ 1 ≤ Nat.log 2 (p - 1) ∧ Nat.log 2 (p - 1) < m := by
  have hpos : p - 1 ≠ 0 := by omega
  have hlo := Nat.pow_log_le_self 2 hpos
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
  refine ⟨?_, ?_, ?_⟩
  · simp only [block, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, ?_⟩, hp⟩
    have : p - 1 < 2 ^ (Nat.log 2 (p - 1) + 1) := hhi
    omega
  · by_contra h
    have h0 : Nat.log 2 (p - 1) = 0 := by omega
    rw [h0] at hhi; norm_num at hhi; omega
  · by_contra h
    have : 2 ^ m ≤ 2 ^ Nat.log 2 (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem block_recip_le {k : ℕ} (hk : 1 ≤ k) : ∑ p ∈ block k, (1 : ℝ) / p ≤ 4 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : ∀ p ∈ block k, (1 : ℝ) / p ≤ 1 / 2 ^ k := by
    intro p hp
    simp only [block, Finset.mem_filter, Finset.mem_Ioc] at hp
    have : (2 : ℝ) ^ k ≤ p := by exact_mod_cast hp.1.1.le
    exact one_div_le_one_div_of_le (by positivity) this
  calc ∑ p ∈ block k, (1 : ℝ) / p ≤ ∑ p ∈ block k, (1 : ℝ) / 2 ^ k := Finset.sum_le_sum hb
    _ = (block k).card / 2 ^ k := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / k := by
      have hc : (k : ℝ) * (block k).card ≤ 2 ^ (k + 2) := by exact_mod_cast cheb_block k
      rw [div_le_div_iff₀ (by positivity) hk']
      calc ((block k).card : ℝ) * k = k * (block k).card := by ring
        _ ≤ 2 ^ (k + 2) := hc
        _ = 4 * 2 ^ k := by ring

/-- odd primes up to `2^m`. -/
def oddPrimes (m : ℕ) : Finset ℕ := (Finset.Ioc 2 (2 ^ m)).filter Nat.Prime

theorem recip_sum_le (m : ℕ) : ∑ p ∈ oddPrimes m, (1 : ℝ) / p ≤ 4 * (harmonic m : ℝ) := by
  classical
  have hmaps : ∀ p ∈ oddPrimes m, Nat.log 2 (p - 1) ∈ Finset.Ico 1 m := by
    intro p hp
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
    have := mem_block_log hp.2 hp.1.1 hp.1.2
    exact Finset.mem_Ico.mpr ⟨this.2.1, this.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ k ∈ Finset.Ico 1 m, ∑ p ∈ oddPrimes m with Nat.log 2 (p - 1) = k, (1 : ℝ) / p
      ≤ ∑ k ∈ Finset.Ico 1 m, (4 : ℝ) / k := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        refine le_trans ?_ (block_recip_le hk1)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, oddPrimes, Finset.mem_Ioc] at hp
          have := mem_block_log hp.1.2 hp.1.1.1 hp.1.1.2
          rw [hp.2] at this
          exact this.1
        · intro _ _ _; positivity
    _ ≤ ∑ k ∈ Finset.Icc 1 m, (4 : ℝ) / k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
        · intro _ _ _; positivity
    _ = 4 * (harmonic m : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring

/-- `p/(p - 3/2) ≤ exp (3/p)` for primes `p ≥ 3`. -/
lemma factor_le_exp {p : ℕ} (hp : 3 ≤ p) : (p : ℝ) / (p - 3 / 2) ≤ Real.exp (3 / p) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (0 : ℝ) < p - 3 / 2 := by linarith
  calc (p : ℝ) / (p - 3 / 2) ≤ 1 + 3 / p := by
        rw [div_le_iff₀ hd]
        have hp0 : (0 : ℝ) < p := by linarith
        field_simp
        nlinarith
    _ = 3 / p + 1 := by ring
    _ ≤ Real.exp (3 / p) := Real.add_one_le_exp _

/-- all primes up to `2^m`. -/
def primesUpTo (m : ℕ) : Finset ℕ := (Finset.range (2 ^ m + 1)).filter Nat.Prime

theorem euler_prod_le {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ primesUpTo m, ((p : ℝ) / (p - 3 / 2)) ≤ 4 * Real.exp 12 * (m : ℝ) ^ 12 := by
  classical
  have hsplit : primesUpTo m = insert 2 (oddPrimes m) := by
    ext p
    simp only [primesUpTo, oddPrimes, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp2 : p = 2
      · left; exact hp2
      · right; exact ⟨⟨by have := h2.two_le; omega, by omega⟩, h2⟩
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        refine ⟨?_, Nat.prime_two⟩
        have : 2 ≤ 2 ^ m := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        omega
      · exact ⟨by omega, h3⟩
  have h2n : (2 : ℕ) ∉ oddPrimes m := by simp [oddPrimes]
  rw [hsplit, Finset.prod_insert h2n]
  have hodd : ∏ p ∈ oddPrimes m, ((p : ℝ) / (p - 3 / 2)) ≤ Real.exp (3 * (4 * (harmonic m : ℝ))) := by
    calc ∏ p ∈ oddPrimes m, ((p : ℝ) / (p - 3 / 2)) ≤ ∏ p ∈ oddPrimes m, Real.exp (3 / p) := by
          apply Finset.prod_le_prod
          · intro p hp
            simp only [oddPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
            have : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
            apply div_nonneg <;> linarith
          · intro p hp
            simp only [oddPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
            exact factor_le_exp (by omega)
      _ = Real.exp (3 * ∑ p ∈ oddPrimes m, (1 : ℝ) / p) := by
          rw [← Real.exp_sum, Finset.mul_sum]; congr 1
          apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ Real.exp (3 * (4 * (harmonic m : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have := recip_sum_le m
          linarith
  have hharm : (harmonic m : ℝ) ≤ 1 + Real.log m := harmonic_le_one_add_log m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp : Real.exp (3 * (4 * (harmonic m : ℝ))) ≤ Real.exp 12 * (m : ℝ) ^ 12 := by
    calc Real.exp (3 * (4 * (harmonic m : ℝ))) ≤ Real.exp (12 + 12 * Real.log m) := by
          apply Real.exp_le_exp.mpr; nlinarith
      _ = Real.exp 12 * (m : ℝ) ^ 12 := by
          rw [Real.exp_add]
          congr 1
          rw [show (12 : ℝ) * Real.log m = ((12 : ℕ) : ℝ) * Real.log m by norm_num, ← Real.log_pow,
            Real.exp_log (by positivity)]
  have h2v : ((2 : ℕ) : ℝ) / ((2 : ℕ) - 3 / 2) = 4 := by norm_num
  rw [h2v]
  calc 4 * ∏ p ∈ oddPrimes m, ((p : ℝ) / (p - 3 / 2)) ≤ 4 * (Real.exp 12 * (m : ℝ) ^ 12) := by
        apply mul_le_mul_of_nonneg_left (le_trans hodd hexp) (by norm_num)
    _ = 4 * Real.exp 12 * (m : ℝ) ^ 12 := by ring

end FactorCounting.NT
