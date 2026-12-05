import Mathlib

/-!
# A divisor bound (notes/04 §28, L2)

`τ(m) = #m.divisors`. Elementary bound, Mathlib only.

* `tau_pow_le`: for every `k` and `m ≥ 1`, `τ(m)^k ≤ (log₂ m + 1)^(k·2^k) · m`.
  Proof: `τ(m) = ∏_{p | m} (a_p + 1)`. For primes `p ≥ 2^k`, `(a+1)^k ≤ (2^a)^k = (2^k)^a ≤ p^a`, so the large primes contribute at
  most `∏ p^{a_p} ≤ m`. There are at most `2^k` primes `p < 2^k`, each with `a_p ≤ log₂ m`.
* `tau_pow_le_sq`: for every `k`, eventually in `N`, every `m ∈ [1, N+1]` has `τ(m)^k ≤ N^2`.
* `tau_le_rpow`: the real form `τ(m) ≤ N^(2/k)` for `k ≥ 1`, and `tau_le_rpow_hundredth`: `τ(m) ≤ N^(1/100)`.
-/

namespace FactorCounting.NT

open Finset Filter

/-- `a + 1 ≤ 2^a`. -/
lemma succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self

/-- For a prime power `p^a ∣ m` (`m ≥ 1`), `a ≤ log₂ m`. -/
lemma factorization_le_log (m p : ℕ) (hm : 1 ≤ m) (hp : p.Prime) : m.factorization p ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
    _ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)

/-- **Divisor bound, explicit form.** `τ(m)^k ≤ (log₂ m + 1)^(k·2^k) · m`. -/
theorem tau_pow_le (k m : ℕ) (hm : 1 ≤ m) :
    m.divisors.card ^ k ≤ (Nat.log 2 m + 1) ^ (k * 2 ^ k) * m := by
  have hm0 : m ≠ 0 := by omega
  rw [Nat.card_divisors hm0]
  set P := m.primeFactors
  set f := m.factorization
  rw [← prod_filter_mul_prod_filter_not P (fun p => p < 2 ^ k), mul_pow]
  set S := P.filter (fun p => p < 2 ^ k)
  set Lg := P.filter (fun p => ¬ p < 2 ^ k)
  -- small primes
  have hS : (∏ p ∈ S, (f p + 1)) ^ k ≤ (Nat.log 2 m + 1) ^ (k * 2 ^ k) := by
    have hcard : S.card ≤ 2 ^ k := by
      calc S.card ≤ (range (2 ^ k)).card := by
            apply card_le_card
            intro p hp; rw [mem_filter] at hp; exact mem_range.mpr hp.2
        _ = 2 ^ k := card_range _
    calc (∏ p ∈ S, (f p + 1)) ^ k ≤ (∏ _p ∈ S, (Nat.log 2 m + 1)) ^ k := by
          apply Nat.pow_le_pow_left
          apply prod_le_prod' (fun p hp => ?_)
          have hpP : p ∈ P := (mem_filter.mp hp).1
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpP
          have h' : f p ≤ Nat.log 2 m := factorization_le_log m p hm hpp
          omega
      _ = (Nat.log 2 m + 1) ^ (k * S.card) := by rw [prod_const, ← pow_mul, mul_comm]
      _ ≤ (Nat.log 2 m + 1) ^ (k * 2 ^ k) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k hcard)
  -- large primes
  have hL : (∏ p ∈ Lg, (f p + 1)) ^ k ≤ m := by
    calc (∏ p ∈ Lg, (f p + 1)) ^ k = ∏ p ∈ Lg, (f p + 1) ^ k := by rw [prod_pow]
      _ ≤ ∏ p ∈ Lg, p ^ f p := by
          apply prod_le_prod' (fun p hp => ?_)
          have hge : 2 ^ k ≤ p := by have := (mem_filter.mp hp).2; omega
          calc (f p + 1) ^ k ≤ (2 ^ f p) ^ k := Nat.pow_le_pow_left (succ_le_two_pow _) _
            _ = (2 ^ k) ^ f p := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ p ^ f p := Nat.pow_le_pow_left hge _
      _ ≤ ∏ p ∈ P, p ^ f p := by
          apply prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
          intro p hp _
          exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      _ = m := Nat.prod_factorization_pow_eq_self hm0
  calc (∏ p ∈ S, (f p + 1)) ^ k * (∏ p ∈ Lg, (f p + 1)) ^ k
      ≤ (Nat.log 2 m + 1) ^ (k * 2 ^ k) * m := Nat.mul_le_mul hS hL

/-- Polynomial versus exponential: for every `C`, eventually `2 (L+1)^C + 1 ≤ 2^L`. -/
lemma eventually_poly_le_two_pow (C : ℕ) : ∃ L0, ∀ L ≥ L0, 2 * (L + 1) ^ C + 1 ≤ 2 ^ L := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)) ^ C / (2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have ht1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ C / (2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hev := (ht1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  rw [eventually_atTop] at hev
  obtain ⟨L1, hL1⟩ := hev
  refine ⟨max L1 2, fun L hL => ?_⟩
  have h1 := hL1 L (le_trans (le_max_left _ _) hL)
  have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hL
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (L + 1) := by positivity
  rw [div_lt_iff₀ hpos] at h1
  have h2 : ((L + 1 : ℕ) : ℝ) ^ C < (2 : ℝ) ^ L / 4 := by
    rw [pow_succ] at h1; linarith
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ L := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL2
  have h3 : (2 * (L + 1) ^ C + 1 : ℝ) ≤ (2 : ℝ) ^ L := by push_cast at h2; nlinarith
  exact_mod_cast h3

/-- **Divisor bound, eventual form.** For every `k`, eventually in `N`, `τ(m)^k ≤ N^2` for all `m ∈ [1, N+1]`. -/
theorem tau_pow_le_sq (k : ℕ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 → ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → m.divisors.card ^ k ≤ N ^ 2 := by
  obtain ⟨L0, hL0⟩ := eventually_poly_le_two_pow (k * 2 ^ k)
  refine ⟨2 ^ L0, fun N hN m hm1 hmN => ?_⟩
  set L := Nat.log 2 (N + 1)
  have hL : L0 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2L : 2 ^ L ≤ N + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpoly := hL0 L hL
  have hlogm : Nat.log 2 m ≤ L := Nat.log_mono_right hmN
  have hX : (Nat.log 2 m + 1) ^ (k * 2 ^ k) ≤ (L + 1) ^ (k * 2 ^ k) :=
    Nat.pow_le_pow_left (by omega) _
  set X := (L + 1) ^ (k * 2 ^ k)
  have h2X : 2 * X ≤ N := by omega
  have hN1 : 1 ≤ N := by have := Nat.one_le_two_pow (n := L0); omega
  calc m.divisors.card ^ k ≤ (Nat.log 2 m + 1) ^ (k * 2 ^ k) * m := tau_pow_le k m hm1
    _ ≤ X * (N + 1) := Nat.mul_le_mul hX hmN
    _ ≤ N ^ 2 := by nlinarith

/-- **Divisor bound, real form.** For `k ≥ 1`, eventually `τ(m) ≤ N^(2/k)` for all `m ∈ [1, N+1]`. -/
theorem tau_le_rpow (k : ℕ) (hk : 1 ≤ k) :
    ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 → ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 →
      (m.divisors.card : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / k) := by
  obtain ⟨N0, hN0⟩ := tau_pow_le_sq k
  refine ⟨N0, fun N hN m hm1 hmN => ?_⟩
  have h := hN0 N hN m hm1 hmN
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx0 : (0 : ℝ) ≤ m.divisors.card := Nat.cast_nonneg _
  have hpow : ((m.divisors.card : ℝ)) ^ k ≤ ((N : ℝ)) ^ 2 := by exact_mod_cast h
  have hroot : (m.divisors.card : ℝ) = (((m.divisors.card : ℝ)) ^ k) ^ ((1 : ℝ) / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, mul_one_div_cancel hkpos.ne', Real.rpow_one]
  have hpk : (0 : ℝ) ≤ ((m.divisors.card : ℝ)) ^ k := pow_nonneg hx0 k
  have hk1 : (0 : ℝ) ≤ (1 : ℝ) / k := le_of_lt (one_div_pos.mpr hkpos)
  calc (m.divisors.card : ℝ) = (((m.divisors.card : ℝ)) ^ k) ^ ((1 : ℝ) / k) := hroot
    _ ≤ ((N : ℝ) ^ 2) ^ ((1 : ℝ) / k) := Real.rpow_le_rpow hpk hpow hk1
    _ = (N : ℝ) ^ ((2 : ℝ) / k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
        congr 1; push_cast; ring

/-- L2 with exponent `1/100`: eventually `τ(m) ≤ N^(1/100)` for all `m ∈ [1, N+1]`. -/
theorem tau_le_rpow_hundredth :
    ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 → ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 →
      (m.divisors.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
  obtain ⟨N0, h⟩ := tau_le_rpow 200 (by norm_num)
  refine ⟨N0, fun N hN m hm1 hmN => ?_⟩
  have := h N hN m hm1 hmN
  have e : (2 : ℝ) / ((200 : ℕ) : ℝ) = 1 / 100 := by norm_num
  rwa [e] at this

end FactorCounting.NT

#print axioms FactorCounting.NT.tau_pow_le
#print axioms FactorCounting.NT.tau_pow_le_sq
#print axioms FactorCounting.NT.tau_le_rpow
#print axioms FactorCounting.NT.tau_le_rpow_hundredth
