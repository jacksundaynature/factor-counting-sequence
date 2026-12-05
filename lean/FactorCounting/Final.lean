import FactorCounting.MainOfF
import FactorCounting.TheoremF
import FactorCounting.DivisorBound

/-!
# The final comparison: Theorem F along `N = M^100`, H6, and the conjecture

Parameters at `N = M^100`: `T = M^80`, `V = M^85`, `Hh = M^84`, `D = M^70`, `E = τm = M`,
`b = M^10`, `K = K M` with `(K M)^5 ≤ 100 log₂ M + 100`.

* `bd_lt`: (H6) for every `J ≥ 1`, eventually `Bd J k < 2^(10 L)` whenever `k^5 ≤ 100 L + 100`.
* `harm_le_log`: `∑_{t ∈ [2, W]} 1/t ≤ log W`.
* `main_of_density`: the density hypothesis (L5, to be supplied by NT/Density.lean) implies `Main`.
-/

namespace FactorCounting

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Crude exponent bound: `Bd J k ≤ 2^(3 (k + J + 2)^4)`. -/
lemma bd_le_pow (J k : ℕ) : Bd J k ≤ 2 ^ (3 * (k + J + 2) ^ 4) := by
  set s := k + J + 2
  set A := k + (J + k) * k + 2
  have hJ2 : 2 * J ≤ 2 ^ J := by
    rcases Nat.eq_zero_or_pos J with h0 | hJ
    · rw [h0]; simp
    calc 2 * J ≤ 2 * 2 ^ (J - 1) := by
          have : J ≤ 2 ^ (J - 1) := by
            have h := Nat.lt_two_pow_self (n := J - 1); omega
          omega
      _ = 2 ^ J := by rw [← pow_succ']; congr 1; omega
  have hV : Vb J k ≤ 2 ^ A := by
    unfold Vb
    have h1 : 2 * J * 2 ^ k ≤ 2 ^ (J + k) := by
      rw [pow_add]; exact Nat.mul_le_mul_right _ hJ2
    have h2 : 2 ^ k * (2 * J * 2 ^ k) ^ k ≤ 2 ^ (k + (J + k) * k) := by
      calc 2 ^ k * (2 * J * 2 ^ k) ^ k ≤ 2 ^ k * (2 ^ (J + k)) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k)
        _ = 2 ^ (k + (J + k) * k) := by rw [← pow_mul, ← pow_add]
    have h3 : 2 ^ (k + (J + k) * k + 2) = 2 ^ (k + (J + k) * k) * 4 := by
      rw [pow_add]; norm_num
    have h4 : 1 ≤ 2 ^ (k + (J + k) * k) := Nat.one_le_two_pow
    show 2 + 2 ^ k * (2 * J * 2 ^ k) ^ k ≤ 2 ^ (k + (J + k) * k + 2)
    omega
  have hlogV : Nat.log 2 (Vb J k) ≤ A := by
    have hpos : Vb J k ≠ 0 := by unfold Vb; omega
    calc Nat.log 2 (Vb J k) ≤ Nat.log 2 (2 ^ A) := Nat.log_mono_right hV
      _ = A := Nat.log_pow (by norm_num) A
  have hbase : 2 * J * Vb J k ≤ 2 ^ (J + A) := by
    rw [pow_add]; exact Nat.mul_le_mul hJ2 hV
  have hpow : (2 * J * Vb J k) ^ (Nat.log 2 (Vb J k)) ≤ 2 ^ ((J + A) * A) := by
    rw [pow_mul]
    calc (2 * J * Vb J k) ^ (Nat.log 2 (Vb J k)) ≤ (2 ^ (J + A)) ^ (Nat.log 2 (Vb J k)) :=
          Nat.pow_le_pow_left hbase _
      _ ≤ (2 ^ (J + A)) ^ A := Nat.pow_le_pow_right Nat.one_le_two_pow hlogV
  have hBd : Bd J k ≤ 2 ^ (A + (J + A) * A + 2) := by
    unfold Bd
    have hm : Vb J k * (2 * J * Vb J k) ^ (Nat.log 2 (Vb J k)) ≤ 2 ^ (A + (J + A) * A) := by
      rw [pow_add]; exact Nat.mul_le_mul hV hpow
    have : 1 ≤ 2 ^ (A + (J + A) * A) := Nat.one_le_two_pow
    have h4 : 2 ^ (A + (J + A) * A + 2) = 4 * 2 ^ (A + (J + A) * A) := by rw [pow_add]; ring
    omega
  refine hBd.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  -- A ≤ s^2, J ≤ s^2, and s^2 + 2 s^4 + 2 ≤ 3 s^4
  have hs2 : 2 ≤ s := by omega
  have hA : A ≤ s ^ 2 := by simp only [A, s]; ring_nf; nlinarith
  have hJs : J ≤ s ^ 2 := by
    have h1 : J ≤ s := by omega
    have h2 : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
    omega
  have h1 : A + (J + A) * A + 2 ≤ s ^ 2 + (2 * s ^ 2) * s ^ 2 + 2 := by
    have := Nat.mul_le_mul (show J + A ≤ 2 * s ^ 2 by omega) hA
    omega
  have h2 : s ^ 2 + 2 ≤ s ^ 4 := by
    have : 4 ≤ s ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-- **(H6)** -/
lemma bd_lt (J : ℕ) : ∃ L0, ∀ k L, L0 ≤ L → k ^ 5 ≤ 100 * L + 100 →
    Bd J k < 2 ^ (10 * L) := by
  refine ⟨3 * (31 * (J + 2)) ^ 4 + 1, fun k L hL hk => ?_⟩
  refine lt_of_le_of_lt (bd_le_pow J k) (Nat.pow_lt_pow_right (by norm_num) ?_)
  by_cases hsmall : k ≤ 30 * (J + 2)
  · have : (k + J + 2) ^ 4 ≤ (31 * (J + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  · push Not at hsmall
    set s := k + J + 2
    have h1 : 30 * s ≤ 31 * k := by omega
    have hA : 30 ^ 4 * s ^ 4 ≤ 31 ^ 4 * k ^ 4 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h1 4
    have hk90 : 61 ≤ k := by omega
    have hB : 61 * k ^ 4 ≤ k ^ 5 := by
      rw [pow_succ]; rw [mul_comm]; exact Nat.mul_le_mul_left _ hk90
    have hb1 : 1 ≤ (31 * (J + 2)) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hL1 : 2 ≤ L := by omega
    norm_num at hA
    omega

/-- `∑_{t ∈ [2, W]} 1/t ≤ log W`. -/
lemma harm_le_log (W : ℕ) : ∑ t ∈ Icc 2 W, (1 : ℝ) / t ≤ Real.log W := by
  induction W with
  | zero => simp
  | succ W ih =>
    rcases Nat.eq_zero_or_pos W with rfl | hW
    · simp
    · rw [show Icc 2 (W + 1) = insert (W + 1) (Icc 2 W) by
          ext t; simp only [mem_insert, mem_Icc]; omega,
        sum_insert (by simp)]
      have hWr : (0 : ℝ) < W := by exact_mod_cast hW
      have hkey : (1 : ℝ) / ((W + 1 : ℕ) : ℝ) ≤ Real.log ((W + 1 : ℕ) : ℝ) - Real.log W := by
        rw [← Real.log_div (by positivity) hWr.ne']
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (W : ℝ) / ((W + 1 : ℕ) : ℝ) by positivity)
        rw [Real.log_div hWr.ne' (by positivity)] at h
        rw [Real.log_div (by positivity) hWr.ne']
        have : (W : ℝ) / ((W + 1 : ℕ) : ℝ) - 1 = -(1 / ((W + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- `log(M^100 + 1) ≤ 1 + 100 M`. -/
lemma log_pow100_le (M : ℕ) (hM : 1 ≤ M) : Real.log ((M : ℝ) ^ 100 + 1) ≤ 1 + 100 * M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (M : ℝ) ^ 100 + 1 ≤ 2 * (M : ℝ) ^ 100 := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ 100 := one_le_pow₀ hMr
    linarith
  have hpos : (0 : ℝ) < (M : ℝ) ^ 100 + 1 := by positivity
  calc Real.log ((M : ℝ) ^ 100 + 1) ≤ Real.log (2 * (M : ℝ) ^ 100) := Real.log_le_log hpos h1
    _ = Real.log 2 + 100 * Real.log M := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 1 + 100 * M := by
        have h2 : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9; linarith
        have h3 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos (by linarith)
        linarith

/-- The divisor bound with an opaque constant (avoids evaluating huge numerals). -/
lemma exists_tau_const : ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ 200 ≤ C * m :=
  exists_card_divisors_pow_le (by norm_num)

/-- Divisor bound at the scale `N = M^100`: `τ(m) ≤ M` for `m ≤ M^100 + 1`, if `M ≥ 2C`. -/
lemma tau_le_M {C M m : ℕ} (hC1 : 1 ≤ C) (hC : ∀ m : ℕ, m.divisors.card ^ 200 ≤ C * m)
    (hM : 2 * C ≤ M) (hm : m ≤ M ^ 100 + 1) : m.divisors.card ≤ M := by
  have h1 := hC m
  have hM1 : 1 ≤ M := by omega
  have h2 : C * m ≤ M ^ 200 := by
    have : 1 ≤ M ^ 100 := Nat.one_le_pow _ _ (by omega)
    calc C * m ≤ C * (2 * M ^ 100) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * C) * M ^ 100 := by ring
      _ ≤ M ^ 100 * M ^ 100 := Nat.mul_le_mul_right _
          (le_trans hM (Nat.le_self_pow (by norm_num) M))
      _ = M ^ 200 := by rw [← pow_add]
  exact (Nat.pow_le_pow_iff_left (by norm_num : (200 : ℕ) ≠ 0)).mp (h1.trans h2)

/-- **The conjecture from the density lemma.** -/
theorem main_of_density (K : ℕ → ℕ) (hK : ∀ M, (K M) ^ 5 ≤ 100 * Nat.log 2 M + 100)
    (hdens : ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 / 2 ∧
      η * (1 + Real.log ((M : ℝ) ^ 100 + 1)) ≤ 1 / 4 ∧
      WindowDensity (fun y => Ω y < K M) (M ^ 100) M η) : Main := by
  classical
  apply main_of_counts
  intro J N0
  obtain ⟨L0, hL0⟩ := bd_lt J
  obtain ⟨M0, hM0⟩ := hdens
  obtain ⟨C, hC1, hC⟩ := exists_tau_const
  obtain ⟨P2, hP2⟩ : ∃ P2, P2 = 2 ^ L0 := ⟨_, rfl⟩
  set M := M0 + N0 + P2 + 2 * C + 30 with hMdef
  have hM30 : 30 ≤ M := by omega
  have hMN0 : N0 ≤ M := by omega
  have hMC : 2 * C ≤ M := by omega
  have hL : L0 ≤ Nat.log 2 M := by
    have : 2 ^ L0 ≤ M := by rw [← hP2]; omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  obtain ⟨η, hη0, hη, hηlog, hD⟩ := hM0 M (by omega)
  clear_value M
  set N := M ^ 100 with hNdef
  have hNM : M ≤ N := Nat.le_self_pow (by norm_num) M
  refine ⟨N, le_trans hMN0 hNM, K M, M ^ 10, ?_, ?_⟩
  · -- (H6)
    have h1 := hL0 (K M) (Nat.log 2 M) hL (hK M)
    have h2 : 2 ^ (10 * Nat.log 2 M) ≤ M ^ 10 := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 10
    omega
  · -- Theorem F at N = M^100
    by_contra hlt
    push Not at hlt
    set X := ((Ico (M ^ 80 + 1) (N + 1)).filter (fun n => Ω (F n) < K M)).card
    have hXle : X ≤ ((Ioc 0 N).filter (fun n => Ω (F n) < K M)).card := by
      apply card_le_card; intro n hn
      simp only [mem_filter, mem_Ico, mem_Ioc] at hn ⊢; exact ⟨⟨by omega, by omega⟩, hn.2⟩
    have hX : X < M ^ 10 := by omega
    have hMr : (30 : ℝ) ≤ M := by exact_mod_cast hM30
    have hM0r : (0 : ℝ) < M := by linarith
    -- harmonic sum
    set Hs := ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t
    have hHs : Hs ≤ Real.log ((M : ℝ) ^ 100 + 1) := by
      have h := harm_le_log (N + 1)
      have hc : ((N + 1 : ℕ) : ℝ) = (M : ℝ) ^ 100 + 1 := by
        simp only [N, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      rw [hc] at h; exact h
    have hHs0 : 0 ≤ Hs := by
      apply Finset.sum_nonneg; intro t _; positivity
    have hlogM := log_pow100_le M (by omega)
    have hlog0 : 0 ≤ Real.log ((M : ℝ) ^ 100 + 1) := by
      have h0 : (0 : ℝ) ≤ (M : ℝ) ^ 100 := by positivity
      exact Real.log_nonneg (by linarith)
    -- κ condition
    have hκ : η / (1 - η) * Hs ≤ 1 / 2 := by
      have h1η : (1 : ℝ) / 2 ≤ 1 - η := by linarith
      have : η / (1 - η) ≤ 2 * η := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc η / (1 - η) * Hs ≤ 2 * η * (1 + Real.log ((M : ℝ) ^ 100 + 1)) := by
            apply mul_le_mul this (by linarith) hHs0 (by positivity)
        _ ≤ 1 / 2 := by linarith
    -- Theorem E side conditions
    have hτ : ∀ n ≤ N, (F n).divisors.card ≤ M := fun n hn =>
      tau_le_M hC1 hC hMC (by have := F_le n; omega)
    have hM1 : 1 ≤ M := by omega
    have hbig : 2 * (((N + 1) / (M ^ 84 + 1)) * ((N + 1) / M ^ 70 + 1)) ^ 2 + 2 ≤ N := by
      have hq1 : (N + 1) / (M ^ 84 + 1) ≤ M ^ 16 := by
        apply Nat.div_le_of_le_mul
        have : 1 ≤ M ^ 16 := Nat.one_le_pow _ _ (by omega)
        have e : (M ^ 84 + 1) * M ^ 16 = N + M ^ 16 := by rw [hNdef]; ring
        omega
      have hq2 : (N + 1) / M ^ 70 + 1 ≤ 2 * M ^ 30 := by
        have : (N + 1) / M ^ 70 ≤ M ^ 30 + 1 := by
          apply Nat.div_le_of_le_mul
          have e : M ^ 70 * (M ^ 30 + 1) = N + M ^ 70 := by rw [hNdef]; ring
          have : 1 ≤ M ^ 70 := Nat.one_le_pow _ _ (by omega)
          omega
        have : 2 ≤ M ^ 30 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
        omega
      have hprod : ((N + 1) / (M ^ 84 + 1)) * ((N + 1) / M ^ 70 + 1) ≤ 2 * M ^ 46 := by
        calc ((N + 1) / (M ^ 84 + 1)) * ((N + 1) / M ^ 70 + 1) ≤ M ^ 16 * (2 * M ^ 30) :=
              Nat.mul_le_mul hq1 hq2
          _ = 2 * M ^ 46 := by ring
      have hsq := Nat.pow_le_pow_left hprod 2
      have h8 : 9 ≤ M ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
      have e : (2 * M ^ 46) ^ 2 = 4 * M ^ 92 := by ring
      have e2 : N = M ^ 8 * M ^ 92 := by rw [hNdef, ← pow_add]
      have : 1 ≤ M ^ 92 := Nat.one_le_pow _ _ (by omega)
      have : 9 * M ^ 92 ≤ M ^ 8 * M ^ 92 := Nat.mul_le_mul_right _ h8
      omega
    -- the real inequalities (H4), (H5)
    have hXr : (X : ℝ) + 1 ≤ (M : ℝ) ^ 10 := by
      have : X + 1 ≤ M ^ 10 := hX
      exact_mod_cast this
    have hSb : 2 * ((M : ℝ) * Hs + 2 * ((X : ℝ) + 1)) ≤ 6 * (M : ℝ) ^ 10 := by
      have h1 : (M : ℝ) * Hs ≤ M * (1 + 100 * M) := mul_le_mul_of_nonneg_left (hHs.trans hlogM) hM0r.le
      have h2 : (M : ℝ) * (1 + 100 * M) ≤ (M : ℝ) ^ 10 := by
        have : (M : ℝ) ^ 10 = M ^ 2 * M ^ 8 := by ring
        have h8 : (30 : ℝ) ^ 8 ≤ (M : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hMr 8
        nlinarith
      linarith
    have hpow : ∀ a b : ℕ, a ≤ b → (M : ℝ) ^ a ≤ (M : ℝ) ^ b := fun a b hab =>
      pow_le_pow_right₀ (by linarith) hab
    apply theoremF_core (N := N) (T := M ^ 80) (K := K M) (E := M) (V := M ^ 85) (Hh := M ^ 84)
      (D := M ^ 70) (τm := M) (η := η) (Nat.one_le_pow _ _ (by omega))
      (Nat.pow_le_pow_right (by omega) (by norm_num)) hD hη0 hη hκ hτ
      (by rw [← pow_succ']) (Nat.one_le_pow _ _ (by omega)) hbig
      (by have := Nat.pow_le_pow_right (show 1 ≤ M by omega) (show 85 ≤ 100 by norm_num); omega)
      (by have := Nat.pow_le_pow_right (show 1 ≤ M by omega) (show 70 ≤ 100 by norm_num); omega)
    · -- (H4)
      push_cast [N]
      have hSb' := hSb
      have h95 : (M : ℝ) ^ 85 * (6 * (M : ℝ) ^ 10) = 6 * (M : ℝ) ^ 95 := by ring
      have hV0 : (0 : ℝ) ≤ (M : ℝ) ^ 85 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hSb hV0
      have h80 := hpow 80 95 (by norm_num)
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 95 := one_le_pow₀ (by linarith)
      have h5 : (30 : ℝ) ^ 5 ≤ (M : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hMr 5
      have e : (M : ℝ) ^ 100 = (M : ℝ) ^ 95 * (M : ℝ) ^ 5 := by ring
      nlinarith
    · -- (H5)
      push_cast
      have hD0 : (0 : ℝ) ≤ (M : ℝ) ^ 70 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hSb hD0
      have e : (M : ℝ) ^ 70 * (6 * (M : ℝ) ^ 10) = 6 * (M : ℝ) ^ 80 := by ring
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 80 := one_le_pow₀ (by linarith)
      have h4 : (30 : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hMr 4
      have e2 : (M : ℝ) ^ 84 = (M : ℝ) ^ 80 * (M : ℝ) ^ 4 := by ring
      nlinarith

end FactorCounting
