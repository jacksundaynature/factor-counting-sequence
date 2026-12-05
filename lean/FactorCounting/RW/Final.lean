import FactorCounting.RW.A2
import FactorCounting.RW.FCore
import FactorCounting.Final
import FactorCounting.NT.FinalDensity

/-!
# Theorem S in the relation world (port of ClassFinal.lean)

For every divisor relation `ρ` (`ρ x x`, `ρ x y → x ∣ y`, no transitivity) and every divisor map `g`,
some class is visited infinitely often in the world `c (n+1) = #{j ≤ n : ρ (g (c j)) (g (c n))}`.
The proof is the one of `ClassFinal.theoremS1` verbatim; the only places where `ρ` differs from `∣`
are Lemma 2.1 (`RW.minClass_le`) and the divisor sums, which become upper bounds.

* `rw_recurs`: some class recurs.
* `rw_cofinite_of_recurs`, `rw_cofinite`: every integer from some point on occurs.
-/

set_option linter.unusedSectionVars false

namespace FactorCounting.RW

open FactorCounting.Gen (DivMap)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- `3 (k + Q + 2)^4 < 10 L` whenever `k^5 ≤ 100 L + 100` and `L` is large. -/
lemma pow4_lt (Q : ℕ) : ∃ L0, ∀ k L, L0 ≤ L → k ^ 5 ≤ 100 * L + 100 → 3 * (k + Q + 2) ^ 4 < 10 * L := by
  refine ⟨3 * (31 * (Q + 2)) ^ 4 + 1, fun k L hL hk => ?_⟩
  by_cases hsmall : k ≤ 30 * (Q + 2)
  · have : (k + Q + 2) ^ 4 ≤ (31 * (Q + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  · push Not at hsmall
    set s := k + Q + 2
    have h1 : 30 * s ≤ 31 * k := by omega
    have hA : 30 ^ 4 * s ^ 4 ≤ 31 ^ 4 * k ^ 4 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h1 4
    have hk61 : 61 ≤ k := by omega
    have hB : 61 * k ^ 4 ≤ k ^ 5 := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hk61
    have hb1 : 1 ≤ (31 * (Q + 2)) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hL1 : 2 ≤ L := by omega
    norm_num at hA
    omega

lemma two_mul_le_two_pow (J : ℕ) : 2 * J ≤ 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos J with h0 | hJ
    · subst h0; simp
    · have : 2 ≤ 2 ^ J := le_trans (by omega) ih
      omega

/-- The total bound of the closing step is at most `2^{3 (k + J + C₀ + 2)^4}`. -/
lemma cl_bound_le (J C₀ T₁ k : ℕ) (hT : T₁ + 1 ≤ C₀) :
    (T₁ + 1) + ((T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k)) *
      (C₀ * (2 * J * ((T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k))) ^
        (Nat.log 2 ((T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k)))) ≤
      2 ^ (3 * (k + (J + C₀) + 2) ^ 4) := by
  set Vc := (T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k)
  set A := C₀ + k + (J + k) * k + 1
  have hJ2 := two_mul_le_two_pow J
  have hC2 : C₀ ≤ 2 ^ C₀ := (Nat.lt_two_pow_self).le
  have hV : Vc ≤ 2 ^ A := by
    have h1 : 2 * J * 2 ^ k ≤ 2 ^ (J + k) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hJ2
    have h2 : 2 ^ k * (2 * J * 2 ^ k) ^ k ≤ 2 ^ (k + (J + k) * k) := by
      calc 2 ^ k * (2 * J * 2 ^ k) ^ k ≤ 2 ^ k * (2 ^ (J + k)) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k)
        _ = 2 ^ (k + (J + k) * k) := by rw [← pow_mul, ← pow_add]
    have h3 : 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k) ≤ 2 ^ C₀ * 2 ^ (k + (J + k) * k) := by
      calc 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k) = C₀ * (2 ^ k * (2 * J * 2 ^ k) ^ k) := by ring
        _ ≤ 2 ^ C₀ * 2 ^ (k + (J + k) * k) := Nat.mul_le_mul hC2 h2
    have h4 : 2 ^ A = 2 ^ C₀ * 2 ^ (k + (J + k) * k) * 2 := by
      simp only [A]; rw [← pow_add, ← pow_succ]; congr 1; ring
    have h5 : 1 ≤ 2 ^ (k + (J + k) * k) := Nat.one_le_two_pow
    have h6 : T₁ + 1 ≤ 2 ^ C₀ := hT.trans hC2
    have h7 : 2 ^ C₀ ≤ 2 ^ C₀ * 2 ^ (k + (J + k) * k) := Nat.le_mul_of_pos_right _ h5
    show (T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k) ≤ 2 ^ A
    omega
  have hlogV : Nat.log 2 Vc ≤ A :=
    (Nat.log_mono_right hV).trans (Nat.log_pow (by norm_num) A).le
  have hbase : 2 * J * Vc ≤ 2 ^ (J + A) := by rw [pow_add]; exact Nat.mul_le_mul hJ2 hV
  have hpow : (2 * J * Vc) ^ (Nat.log 2 Vc) ≤ 2 ^ ((J + A) * A) := by
    rw [pow_mul]
    calc (2 * J * Vc) ^ (Nat.log 2 Vc) ≤ (2 ^ (J + A)) ^ (Nat.log 2 Vc) := Nat.pow_le_pow_left hbase _
      _ ≤ (2 ^ (J + A)) ^ A := Nat.pow_le_pow_right Nat.one_le_two_pow hlogV
  have hm : Vc * (C₀ * (2 * J * Vc) ^ (Nat.log 2 Vc)) ≤ 2 ^ (A + C₀ + (J + A) * A) := by
    rw [pow_add, pow_add]
    calc Vc * (C₀ * (2 * J * Vc) ^ (Nat.log 2 Vc)) ≤ 2 ^ A * (2 ^ C₀ * 2 ^ ((J + A) * A)) :=
          Nat.mul_le_mul hV (Nat.mul_le_mul hC2 hpow)
      _ = 2 ^ A * 2 ^ C₀ * 2 ^ ((J + A) * A) := by ring
  have hT2 : T₁ + 1 ≤ 2 ^ (A + C₀ + (J + A) * A) :=
    le_trans (hT.trans hC2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have htot : (T₁ + 1) + Vc * (C₀ * (2 * J * Vc) ^ (Nat.log 2 Vc)) ≤
      2 ^ (A + C₀ + (J + A) * A + 1) := by
    rw [pow_succ]; omega
  refine htot.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  set s := k + (J + C₀) + 2
  have hs2 : 2 ≤ s := by omega
  have hA : A ≤ s ^ 2 := by simp only [A, s]; ring_nf; nlinarith
  have hJs : J + A ≤ 2 * s ^ 2 := by
    have : J ≤ s ^ 2 := le_trans (by omega : J ≤ s) (Nat.le_self_pow (by norm_num) s)
    omega
  have hCs : C₀ ≤ s := by omega
  have h1 : A + C₀ + (J + A) * A + 1 ≤ s ^ 2 + s + (2 * s ^ 2) * s ^ 2 + 1 := by
    have := Nat.mul_le_mul hJs hA
    omega
  have h2 : s ^ 2 + s + 1 ≤ s ^ 4 := by
    have : 4 ≤ s ^ 2 := by nlinarith
    have : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
    nlinarith
  nlinarith

/-- **Theorem S, relation world**: for every divisor relation `ρ` and divisor map `g`, some class is
visited infinitely often. -/
theorem rw_recurs (ρ : ℕ → ℕ → Prop) [DecidableRel ρ] [IsDivRel ρ] (g : ℕ → ℕ) (hg : DivMap g) :
    ∃ s, ∀ N, ∃ n > N, g (c ρ g n) = s := by
  by_contra hcon
  push Not at hcon
  have h : NoRec ρ g := hcon
  obtain ⟨J, C₀, T₁, hJ, hC₀, hT₁, hT₁C, hocc⟩ := cl_occ_pow hg h
  obtain ⟨L0, hL0⟩ := pow4_lt (J + C₀)
  obtain ⟨M0, hM0⟩ := NT.hdensf
  obtain ⟨M1, hM1⟩ := NT.Kf_eventually
  obtain ⟨Cτ, hC1, hC⟩ := exists_tau_const
  obtain ⟨P2, hP2⟩ : ∃ P2, P2 = 2 ^ L0 := ⟨_, rfl⟩
  set M := M0 + M1 + P2 + 2 * Cτ + 30 with hMdef
  have hM30 : 30 ≤ M := by omega
  have hMC : 2 * Cτ ≤ M := by omega
  have hL : L0 ≤ Nat.log 2 M := by
    have : 2 ^ L0 ≤ M := by rw [← hP2]; omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  obtain ⟨η, hη0, hη, hηlog, hD⟩ := hM0 M (by omega)
  have hKeq : NT.Kf M = NT.Kd (M ^ 100) := hM1 M (by omega)
  have hk5 := NT.hKf M
  clear_value M
  set N := M ^ 100 with hNdef
  set k := NT.Kf M with hkdef
  have hM1' : 1 ≤ M := by omega
  have hK1 : 1 ≤ k := by
    rw [hKeq]
    have h4 : 2 ^ 2 ≤ N := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
    have hl : 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h4
    have hll : 1 ≤ Nat.log 2 (Nat.log 2 N) :=
      Nat.le_log_of_pow_le (by norm_num) (by simpa using hl)
    unfold NT.Kd NT.jd; omega
  set X := ((Ico (M ^ 80 + 1) (N + 1)).filter (fun n => Ω (g (c ρ g n)) < k)).card with hXdef
  -- Theorem F (class form): X ≥ M^10
  have hXbig : M ^ 10 ≤ X := by
    by_contra hlt
    push Not at hlt
    have hMr : (30 : ℝ) ≤ M := by exact_mod_cast hM30
    have hM0r : (0 : ℝ) < M := by linarith
    set Hs := ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t
    have hHs : Hs ≤ Real.log ((M : ℝ) ^ 100 + 1) := by
      have h' := harm_le_log (N + 1)
      have hc' : ((N + 1 : ℕ) : ℝ) = (M : ℝ) ^ 100 + 1 := by
        simp only [N, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      rw [hc'] at h'; exact h'
    have hHs0 : 0 ≤ Hs := by apply Finset.sum_nonneg; intro t _; positivity
    have hlogM := log_pow100_le M hM1'
    have hκ : η / (1 - η) * Hs ≤ 1 / 2 := by
      have h1η : (1 : ℝ) / 2 ≤ 1 - η := by linarith
      have : η / (1 - η) ≤ 2 * η := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc η / (1 - η) * Hs ≤ 2 * η * (1 + Real.log ((M : ℝ) ^ 100 + 1)) := by
            apply mul_le_mul this (by linarith) hHs0 (by positivity)
        _ ≤ 1 / 2 := by linarith
    have hτ : ∀ n ≤ N, (c ρ g n).divisors.card ≤ M := fun n hn =>
      tau_le_M hC1 hC hMC (by have := c_le (ρ := ρ) (g := g) n; omega)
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
      have e2 : N = M ^ 8 * M ^ 92 := by rw [hNdef, ← pow_add]
      have h92 : 2 ≤ M ^ 92 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
      calc 2 * (((N + 1) / (M ^ 84 + 1)) * ((N + 1) / M ^ 70 + 1)) ^ 2 + 2
          ≤ 2 * (2 * M ^ 46) ^ 2 + 2 := by gcongr
        _ = 8 * M ^ 92 + 2 := by ring
        _ ≤ 9 * M ^ 92 := by omega
        _ ≤ M ^ 8 * M ^ 92 := Nat.mul_le_mul_right _ h8
        _ = N := e2.symm
    have hXr : (X : ℝ) + 1 ≤ (M : ℝ) ^ 10 := by
      have : X + 1 ≤ M ^ 10 := hlt
      exact_mod_cast this
    have hSb : 2 * ((M : ℝ) * Hs + 3 * ((X : ℝ) + 1)) ≤ 8 * (M : ℝ) ^ 10 := by
      have h1 : (M : ℝ) * Hs ≤ M * (1 + 100 * M) :=
        mul_le_mul_of_nonneg_left (hHs.trans hlogM) hM0r.le
      have h2 : (M : ℝ) * (1 + 100 * M) ≤ (M : ℝ) ^ 10 := by
        have : (M : ℝ) ^ 10 = M ^ 2 * M ^ 8 := by ring
        have h8 : (30 : ℝ) ^ 8 ≤ (M : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hMr 8
        nlinarith
      linarith
    have hpow : ∀ a b : ℕ, a ≤ b → (M : ℝ) ^ a ≤ (M : ℝ) ^ b := fun a b hab =>
      pow_le_pow_right₀ (by linarith) hab
    apply cl_theoremF_core hg (N := N) (T := M ^ 80) (K := k) (E := M) (V := M ^ 85)
      (Hh := M ^ 84) (D := M ^ 70) (τm := M) (η := η) (Nat.one_le_pow _ _ (by omega))
      (Nat.pow_le_pow_right (by omega) (by norm_num)) hK1 hD hη0 hη hκ hτ
      (by rw [← pow_succ']) (Nat.one_le_pow _ _ (by omega)) hbig
      (by have := Nat.pow_le_pow_right (show 1 ≤ M by omega) (show 85 ≤ 100 by norm_num); omega)
      (by have := Nat.pow_le_pow_right (show 1 ≤ M by omega) (show 70 ≤ 100 by norm_num); omega)
    · -- (H4')
      push_cast [N]
      have hV0 : (0 : ℝ) ≤ (M : ℝ) ^ 85 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hSb hV0
      have h80 := hpow 80 95 (by norm_num)
      have h10 := hpow 10 95 (by norm_num)
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 95 := one_le_pow₀ (by linarith)
      have h5 : (30 : ℝ) ^ 5 ≤ (M : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hMr 5
      have e : (M : ℝ) ^ 100 = (M : ℝ) ^ 95 * (M : ℝ) ^ 5 := by ring
      have e2 : (M : ℝ) ^ 85 * (8 * (M : ℝ) ^ 10) = 8 * (M : ℝ) ^ 95 := by ring
      nlinarith
    · -- (H5')
      push_cast
      have hD0 : (0 : ℝ) ≤ (M : ℝ) ^ 70 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hSb hD0
      have e : (M : ℝ) ^ 70 * (8 * (M : ℝ) ^ 10) = 8 * (M : ℝ) ^ 80 := by ring
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 80 := one_le_pow₀ (by linarith)
      have h4 : (30 : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hMr 4
      have e2 : (M : ℝ) ^ 84 = (M : ℝ) ^ 80 * (M : ℝ) ^ 4 := by ring
      nlinarith
    · -- (H5'')
      show M ^ 80 + 1 + X ≤ M ^ 84
      have h10 : M ^ 10 ≤ M ^ 80 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h84 : 3 * M ^ 80 ≤ M ^ 84 := by
        have : M ^ 84 = M ^ 80 * M ^ 4 := by rw [← pow_add]
        have : 3 ≤ M ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) M)
        have : 1 ≤ M ^ 80 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have : 1 ≤ M ^ 80 := Nat.one_le_pow _ _ (by omega)
      omega
  -- closing: low times give small successors, but few small terms exist
  set Vc := (T₁ + 1) + 2 ^ k * (C₀ * (2 * J * 2 ^ k) ^ k)
  have hmaps : ∀ n ∈ (Ico (M ^ 80 + 1) (N + 1)).filter (fun n => Ω (g (c ρ g n)) < k),
      n + 1 ∈ (range (N + 1 + 1)).filter (fun m => c ρ g m ≤ Vc) := by
    intro n hn
    simp only [mem_filter, mem_Ico] at hn
    simp only [mem_filter, mem_range]
    exact ⟨by omega, cl_succ_le hT₁ hJ hocc hn.2 (cl_pos (ρ := ρ) hg n)⟩
  have hcard := card_le_card_of_injOn (fun n => n + 1) hmaps (fun a _ b _ hab => by simpa using hab)
  have hsmall := cl_count_small hg hT₁ hJ hocc (N + 1) Vc
  have hbound : (T₁ + 1) + Vc * (C₀ * (2 * J * Vc) ^ (Nat.log 2 Vc)) ≤
      2 ^ (3 * (k + (J + C₀) + 2) ^ 4) := cl_bound_le J C₀ T₁ k hT₁C
  have hexp := hL0 k (Nat.log 2 M) hL hk5
  have h2L : 2 ^ (3 * (k + (J + C₀) + 2) ^ 4) < 2 ^ (10 * Nat.log 2 M) :=
    Nat.pow_lt_pow_right (by norm_num) hexp
  have hM10 : 2 ^ (10 * Nat.log 2 M) ≤ M ^ 10 := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 10
  have hX' : X ≤ ((range (N + 1 + 1)).filter (fun m => c ρ g m ≤ Vc)).card := hcard
  omega

variable {ρ : ℕ → ℕ → Prop} [DecidableRel ρ] [IsDivRel ρ] {g : ℕ → ℕ}

/-- **Lemma 1.2, relation world.** If some class recurs, every integer from some point on occurs. -/
theorem rw_cofinite_of_recurs (hg : DivMap g) (hrec : ∃ s, ∀ N, ∃ n > N, g (c ρ g n) = s) :
    ∃ K0, ∀ y ≥ K0, ∃ n, c ρ g n = y := by
  classical
  set s := Nat.find hrec
  have hs : ∀ N, ∃ n > N, g (c ρ g n) = s := Nat.find_spec hrec
  have hdiv : ∀ d ∈ s.divisors.filter (· < s), ∃ N, ∀ n > N, g (c ρ g n) ≠ d := by
    intro d hd
    have hlt : d < s := (Finset.mem_filter.mp hd).2
    have := Nat.find_min hrec hlt
    push Not at this
    exact this
  obtain ⟨T0, hT0⟩ := eventually_avoid_set _ hdiv
  obtain ⟨i, hi, fi⟩ := hs T0
  have hspos : 0 < s := by rw [← fi]; exact cl_pos (ρ := ρ) hg i
  have stable : ∀ n > i, ρ (g (c ρ g n)) s → g (c ρ g n) = s := by
    intro n hn hd
    by_contra hne
    have hd' := IsDivRel.dvd (ρ := ρ) hd
    have hle : g (c ρ g n) ≤ s := Nat.le_of_dvd hspos hd'
    exact hT0 n (by omega) (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd', hspos.ne'⟩, lt_of_le_of_ne hle hne⟩)
  refine ⟨Dg ρ g i s, fun y hy => ?_⟩
  obtain ⟨n, _, fn, sn⟩ := class_returns fi hs stable (y - Dg ρ g i s)
  exact ⟨n + 1, by rw [c_succ, fn, sn]; omega⟩

/-- **Theorem S, cofinite form, relation world.** -/
theorem rw_cofinite (hg : DivMap g) : ∃ K0, ∀ y ≥ K0, ∃ n, c ρ g n = y :=
  rw_cofinite_of_recurs hg (rw_recurs ρ g hg)

end FactorCounting.RW
