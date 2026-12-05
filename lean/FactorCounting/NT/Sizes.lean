import FactorCounting.NT.ExplicitPoly

/-!
# Size conditions for `theoremF_core` (proposed encoding)

Mathlib only. With `L = Nat.log 2 N` (so `2^L ≤ N < 2^(L+1)`), the parameters are
* `T = 2^(4L/5)`, `V = 2^(17L/20)`, `Hh = 2^(21L/25)`, `D = 2^(7L/10)` (sizes `N^0.8`, `N^0.85`, `N^0.84`, `N^0.7`),
* `τm = 2^(L/200)`, `E = 2^(L/100)` (= `Ed N` of `NT/Density.lean`), `b = 2^(L/10)`, `η = 1/(4(L+1))`
(all divisions are `ℕ` floor divisions).

`sizes_eventually`: for all large `N`, all the numerical hypotheses of `theoremF_core` hold with these parameters:
`1 ≤ T ≤ N`, `τm * Hh ≤ V`, `1 ≤ D`, `V ≤ N+1`, `D ≤ N+2`, `hbig`, `0 ≤ η ≤ 1/2`, `η/(1-η) · Hs ≤ 1/2`, the divisor bound
`τ(m) ≤ τm` for every `m ∈ [1, N+1]`, and (H4), (H5) for every `X < b` (in the real form used by `theoremF_core`, with
`Hs = ∑_{t ∈ [2, N+1]} 1/t`).
-/

namespace FactorCounting.NT.Sizes

open Finset Filter

/-! ### Copies of general lemmas (renamed, to avoid clashes with the other `NT` files) -/

lemma hs_le_log (W : ℕ) : ∑ t ∈ Icc 2 W, (1 : ℝ) / t ≤ Real.log W := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp
  have h1 : ((harmonic W : ℚ) : ℝ) = ∑ i ∈ Icc 1 W, (1 : ℝ) / i := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  have hset : Icc 1 W = insert 1 (Icc 2 W) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hsplit : ∑ i ∈ Icc 1 W, (1 : ℝ) / i = 1 + ∑ t ∈ Icc 2 W, (1 : ℝ) / t := by
    rw [hset, sum_insert (by simp)]; simp
  have := harmonic_le_one_add_log W
  linarith

lemma ev_poly (c C : ℕ) : ∃ L0, ∀ ℓ ≥ L0, c * (ℓ + 1) ^ C + c ≤ 2 ^ ℓ := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)) ^ C / (2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have ht1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ C / (2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hcpos : (0 : ℝ) < 1 / (4 * ((c : ℝ) + 1)) := by positivity
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds hcpos))
  refine ⟨max L1 (2 * c + 2), fun ℓ hℓ => ?_⟩
  have h1 := hL1 ℓ (le_trans (le_max_left _ _) hℓ)
  have hℓc : 2 * c + 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
  rw [div_lt_iff₀ hpos] at h1
  have hA : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / 2 := by
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have : ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
      rw [pow_succ] at h1
      have e : 1 / (4 * ((c : ℝ) + 1)) * ((2 : ℝ) ^ ℓ * 2) = (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
        field_simp; ring
      linarith
    calc (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (c : ℝ) * ((2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left this hc0
      _ ≤ (2 : ℝ) ^ ℓ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
          nlinarith
  have hB : (c : ℝ) ≤ (2 : ℝ) ^ ℓ / 2 := by
    have h2 : 2 * c + 2 ≤ 2 ^ ℓ := le_trans hℓc (Nat.lt_two_pow_self).le
    have : ((2 * c + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h2
    push_cast at this; linarith
  have : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C + c ≤ (2 : ℝ) ^ ℓ := by linarith
  exact_mod_cast this

lemma factorization_le_log' (m p : ℕ) (hm : 1 ≤ m) (hp : p.Prime) : m.factorization p ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
    _ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)

lemma tau_pow_le' (k m : ℕ) (hm : 1 ≤ m) :
    m.divisors.card ^ k ≤ (Nat.log 2 m + 1) ^ (k * 2 ^ k) * m := by
  have hm0 : m ≠ 0 := by omega
  rw [Nat.card_divisors hm0]
  set P := m.primeFactors
  set f := m.factorization
  rw [← prod_filter_mul_prod_filter_not P (fun p => p < 2 ^ k), mul_pow]
  set S := P.filter (fun p => p < 2 ^ k)
  set Lg := P.filter (fun p => ¬ p < 2 ^ k)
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
          have h' : f p ≤ Nat.log 2 m := factorization_le_log' m p hm hpp
          omega
      _ = (Nat.log 2 m + 1) ^ (k * S.card) := by rw [prod_const, ← pow_mul, mul_comm]
      _ ≤ (Nat.log 2 m + 1) ^ (k * 2 ^ k) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k hcard)
  have hL : (∏ p ∈ Lg, (f p + 1)) ^ k ≤ m := by
    calc (∏ p ∈ Lg, (f p + 1)) ^ k = ∏ p ∈ Lg, (f p + 1) ^ k := by rw [prod_pow]
      _ ≤ ∏ p ∈ Lg, p ^ f p := by
          apply prod_le_prod' (fun p hp => ?_)
          have hge : 2 ^ k ≤ p := by have := (mem_filter.mp hp).2; omega
          calc (f p + 1) ^ k ≤ (2 ^ f p) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
            _ = (2 ^ k) ^ f p := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ p ^ f p := Nat.pow_le_pow_left hge _
      _ ≤ ∏ p ∈ P, p ^ f p := by
          apply prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
          intro p hp _
          exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      _ = m := Nat.prod_factorization_pow_eq_self hm0
  calc (∏ p ∈ S, (f p + 1)) ^ k * (∏ p ∈ Lg, (f p + 1)) ^ k
      ≤ (Nat.log 2 m + 1) ^ (k * 2 ^ k) * m := Nat.mul_le_mul hS hL

/-! ### The parameters -/

/-- `L = log₂ N`. -/
def Lg (N : ℕ) : ℕ := Nat.log 2 N
def Tp (N : ℕ) : ℕ := 2 ^ (4 * Lg N / 5)
def Vp (N : ℕ) : ℕ := 2 ^ (17 * Lg N / 20)
def Hp (N : ℕ) : ℕ := 2 ^ (21 * Lg N / 25)
def Dp (N : ℕ) : ℕ := 2 ^ (7 * Lg N / 10)
def τp (N : ℕ) : ℕ := 2 ^ (Lg N / 200)
def Ep (N : ℕ) : ℕ := 2 ^ (Lg N / 100)
def bp (N : ℕ) : ℕ := 2 ^ (Lg N / 10)
noncomputable def ηp (N : ℕ) : ℝ := 1 / (4 * ((Lg N : ℝ) + 1))

lemma two_pow_Lg_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ Lg N ≤ N := Nat.pow_log_le_self 2 (by omega)
lemma lt_two_pow_Lg (N : ℕ) : N < 2 ^ (Lg N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N

/-- `Hs ≤ L + 1`. -/
lemma Hs_le (N : ℕ) : ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t ≤ (Lg N : ℝ) + 1 := by
  have h1 := hs_le_log (N + 1)
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Lg N + 1) := by exact_mod_cast lt_two_pow_Lg N
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ ((Lg N : ℝ) + 1) * Real.log 2 := by
    calc Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (Lg N + 1)) := Real.log_le_log hpos hN1
      _ = ((Lg N : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hL0 : (0 : ℝ) ≤ (Lg N : ℝ) + 1 := by positivity
  push_cast at h1 h2
  nlinarith

/-! ### The size conditions -/

/-- `(N+1)/(2^h) ≤ 2^(L+1-h)` for `h ≤ L+1`. -/
lemma div_pow_le (N h : ℕ) (hh : h ≤ Lg N + 1) : (N + 1) / 2 ^ h ≤ 2 ^ (Lg N + 1 - h) := by
  have hle : N + 1 ≤ 2 ^ (Lg N + 1) := lt_two_pow_Lg N
  calc (N + 1) / 2 ^ h ≤ 2 ^ (Lg N + 1) / 2 ^ h := Nat.div_le_div_right hle
    _ = 2 ^ (Lg N + 1 - h) := Nat.pow_div hh (by norm_num)

theorem hbig_at (N : ℕ) (hN : 2 ^ 200 ≤ N) :
    2 * (((N + 1) / (Hp N + 1)) * ((N + 1) / Dp N + 1)) ^ 2 + 2 ≤ N := by
  set L := Lg N
  have hL : 200 ≤ L := Nat.le_log_of_pow_le (by norm_num) hN
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have h2L : 2 ^ L ≤ N := two_pow_Lg_le hN1
  set h := 21 * L / 25 with hh_def
  set d := 7 * L / 10 with hd_def
  have hDp : Dp N = 2 ^ d := rfl
  rw [hDp]
  have hA : (N + 1) / (Hp N + 1) ≤ 2 ^ (L + 1 - h) := by
    calc (N + 1) / (Hp N + 1) ≤ (N + 1) / Hp N := Nat.div_le_div_left (by omega) (by unfold Hp; positivity)
      _ ≤ 2 ^ (L + 1 - h) := div_pow_le N h (by omega)
  have hB : (N + 1) / 2 ^ d + 1 ≤ 2 ^ (L + 2 - d) := by
    have := div_pow_le N d (by omega)
    change (N + 1) / 2 ^ d ≤ 2 ^ (L + 1 - d) at this
    have h1 : 1 ≤ 2 ^ (L + 1 - d) := Nat.one_le_two_pow
    have e : 2 ^ (L + 2 - d) = 2 * 2 ^ (L + 1 - d) := by
      rw [show L + 2 - d = (L + 1 - d) + 1 by omega, pow_succ]; ring
    omega
  have hprod : ((N + 1) / (Hp N + 1)) * ((N + 1) / 2 ^ d + 1) ≤ 2 ^ ((L + 1 - h) + (L + 2 - d)) := by
    rw [pow_add]; exact Nat.mul_le_mul hA hB
  have hsq : (((N + 1) / (Hp N + 1)) * ((N + 1) / 2 ^ d + 1)) ^ 2 ≤ 2 ^ (2 * ((L + 1 - h) + (L + 2 - d))) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hprod 2
  have hexp : 2 * ((L + 1 - h) + (L + 2 - d)) + 2 ≤ L := by omega
  have h3 : 2 * 2 ^ (2 * ((L + 1 - h) + (L + 2 - d))) + 2 ≤ 2 ^ L := by
    have h4 : 2 ^ (2 * ((L + 1 - h) + (L + 2 - d)) + 2) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hexp
    have h5 : 1 ≤ 2 ^ (2 * ((L + 1 - h) + (L + 2 - d))) := Nat.one_le_two_pow
    rw [pow_add] at h4; omega
  omega

theorem hbig_eventually : ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 →
    2 * (((N + 1) / (Hp N + 1)) * ((N + 1) / Dp N + 1)) ^ 2 + 2 ≤ N :=
  ⟨2 ^ 200, fun N hN => hbig_at N hN⟩

theorem basic_eventually : ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 →
    1 ≤ Tp N ∧ Tp N ≤ N ∧ τp N * Hp N ≤ Vp N ∧ 1 ≤ Dp N ∧ Vp N ≤ N + 1 ∧ Dp N ≤ N + 2 := by
  refine ⟨2 ^ 200, fun N hN => ?_⟩
  have hL : 200 ≤ Lg N := Nat.le_log_of_pow_le (by norm_num) hN
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have h2L : 2 ^ Lg N ≤ N := two_pow_Lg_le hN1
  have pw : ∀ e, e ≤ Lg N → 2 ^ e ≤ N := fun e he => le_trans (Nat.pow_le_pow_right (by norm_num) he) h2L
  refine ⟨Nat.one_le_two_pow, pw _ (by omega), ?_, Nat.one_le_two_pow, ?_, ?_⟩
  · unfold τp Hp Vp; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · have := pw (17 * Lg N / 20) (by omega); unfold Vp; omega
  · have := pw (7 * Lg N / 10) (by omega); unfold Dp; omega

theorem eta_eventually (N : ℕ) :
    0 ≤ ηp N ∧ ηp N ≤ 1 / 2 ∧ ηp N / (1 - ηp N) * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t ≤ 1 / 2 := by
  have hL0 : (0 : ℝ) ≤ (Lg N : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < 4 * ((Lg N : ℝ) + 1) := by positivity
  have hη0 : 0 ≤ ηp N := by unfold ηp; positivity
  have hη4 : ηp N ≤ 1 / 4 := by
    unfold ηp; rw [div_le_div_iff₀ hpos (by norm_num)]; nlinarith
  refine ⟨hη0, by linarith, ?_⟩
  have hHs := Hs_le N
  have hHs0 : 0 ≤ ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t := sum_nonneg fun t _ => by positivity
  have h1 : ηp N / (1 - ηp N) ≤ 2 * ηp N := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : 2 * ηp N * ((Lg N : ℝ) + 1) = 1 / 2 := by
    unfold ηp; field_simp; ring
  calc ηp N / (1 - ηp N) * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t
      ≤ 2 * ηp N * ((Lg N : ℝ) + 1) := by
        apply mul_le_mul h1 hHs hHs0 (by linarith)
    _ = 1 / 2 := h2

/-- The divisor bound at a given `N`, from any threshold `L0` for the polylog comparison. -/
theorem tau_at (L0 : ℕ)
    (hL0 : ∀ ℓ ≥ L0, 2 ^ (800 * 2 ^ 800) * (ℓ + 1) ^ (800 * 2 ^ 800) + 2 ^ (800 * 2 ^ 800) ≤ 2 ^ ℓ)
    (N : ℕ) (hN : 2 ^ (L0 + 400) ≤ N) : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → m.divisors.card ≤ τp N := by
  intro m hm1 hmN
  set C := 800 * 2 ^ 800
  set L := Lg N
  have hL : L0 + 400 ≤ L := Nat.le_log_of_pow_le (by norm_num) hN
  have hpoly := hL0 L (by omega)
  have hlogm : Nat.log 2 m ≤ L + 1 := by
    have h1 : m ≤ 2 ^ (L + 1) := le_trans hmN (lt_two_pow_Lg N)
    have h2 : 2 ^ (L + 1) < 2 ^ (L + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt h1 h2)
    omega
  have hbase : (Nat.log 2 m + 1) ^ C ≤ 2 ^ L := by
    calc (Nat.log 2 m + 1) ^ C ≤ (2 * (L + 1)) ^ C := Nat.pow_le_pow_left (by omega) C
      _ = 2 ^ C * (L + 1) ^ C := mul_pow _ _ _
      _ ≤ 2 ^ L := le_trans (Nat.le_add_right _ _) hpoly
  have hmle : m ≤ 2 ^ (L + 1) := le_trans hmN (lt_two_pow_Lg N)
  have hτ : m.divisors.card ^ 800 ≤ 2 ^ (2 * L + 1) := by
    calc m.divisors.card ^ 800 ≤ (Nat.log 2 m + 1) ^ C * m := tau_pow_le' 800 m hm1
      _ ≤ 2 ^ L * 2 ^ (L + 1) := Nat.mul_le_mul hbase hmle
      _ = 2 ^ (2 * L + 1) := by rw [← pow_add]; congr 1; ring
  have hexp : 2 * L + 1 ≤ 800 * (L / 200) := by omega
  have : m.divisors.card ^ 800 ≤ (τp N) ^ 800 := by
    unfold τp; rw [← pow_mul]
    exact le_trans hτ (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this

/-- (H4) and (H5) at a given `N`, from any threshold `q0` for `700 (q+1) + 700 ≤ 2^q`. -/
theorem H45_at (q0 : ℕ) (hq0 : ∀ ℓ ≥ q0, 700 * (ℓ + 1) ^ 1 + 700 ≤ 2 ^ ℓ) (N : ℕ) (hN : 2 ^ (50 * q0 + 100) ≤ N) :
    ∀ X : ℕ, X < bp N →
    4 * ((Tp N : ℝ) + 1 + Vp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1)))) < N ∧
    (Tp N : ℝ) + 1 + Dp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1))) ≤ Hp N := by
  intro X hX
  set L := Lg N
  have hL : 50 * q0 + 100 ≤ L := Nat.le_log_of_pow_le (by norm_num) hN
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have h2L : ((2 : ℝ) ^ L) ≤ N := by exact_mod_cast two_pow_Lg_le hN1
  set q := L / 25 with hq_def
  have hq : q0 ≤ q := by omega
  have hpq := hq0 q hq
  simp only [pow_one] at hpq
  -- Sb ≤ 6 (L+1) 2^b
  set Hs := ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t
  have hHs := Hs_le N
  have hHs0 : 0 ≤ Hs := sum_nonneg fun t _ => by positivity
  set b := L / 10 with hb_def
  set e := L / 100 with he_def
  have hXb : ((X : ℝ) + 1) ≤ (2 : ℝ) ^ b := by
    have : X + 1 ≤ 2 ^ b := hX
    exact_mod_cast this
  have hEb : ((Ep N : ℕ) : ℝ) ≤ (2 : ℝ) ^ b := by
    unfold Ep; push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg _; linarith
  have h2b : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
  have hSb : 2 * ((Ep N : ℝ) * Hs + 2 * ((X : ℝ) + 1)) ≤ 6 * ((L : ℝ) + 1) * (2 : ℝ) ^ b := by
    have hE0 : (0 : ℝ) ≤ (Ep N : ℝ) := Nat.cast_nonneg _
    have : (Ep N : ℝ) * Hs ≤ (2 : ℝ) ^ b * ((L : ℝ) + 1) := mul_le_mul hEb hHs hHs0 h2b
    nlinarith
  have hSb0 : 0 ≤ 2 * ((Ep N : ℝ) * Hs + 2 * ((X : ℝ) + 1)) := by
    have : (0 : ℝ) ≤ (Ep N : ℝ) * Hs := mul_nonneg (Nat.cast_nonneg _) hHs0
    have : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
    linarith
  -- poly bound: 500 (q+1) + 500 ≤ 2^q, and L + 1 ≤ 25 (q + 1)
  have hLq : ((L : ℝ) + 1) ≤ 25 * ((q : ℝ) + 1) := by
    have : L + 1 ≤ 25 * (q + 1) := by omega
    exact_mod_cast this
  have hpqR : (700 : ℝ) * ((q : ℝ) + 1) + 700 ≤ (2 : ℝ) ^ q := by exact_mod_cast hpq
  have hq0R : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hpoly : 8 + 24 * ((L : ℝ) + 1) < (2 : ℝ) ^ q := by linarith
  have h2q : (0 : ℝ) ≤ (2 : ℝ) ^ q := by positivity
  set t := 4 * L / 5 with ht_def
  have hT : ((Tp N : ℕ) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ t := by
    unfold Tp; push_cast; have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num); linarith
  constructor
  · -- H4: exponents 17L/20 + L/10 ≤ L - q and 4L/5 ≤ L - q
    have e1 : ((Vp N : ℕ) : ℝ) * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (L - q) := by
      unfold Vp; push_cast; rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (L - q) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e3 : (2 : ℝ) ^ (L - q) * (2 : ℝ) ^ q = (2 : ℝ) ^ L := by rw [← pow_add]; congr 1; omega
    have hV0 : (0 : ℝ) ≤ (Vp N : ℝ) := Nat.cast_nonneg _
    have hVS : (Vp N : ℝ) * (2 * ((Ep N : ℝ) * Hs + 2 * ((X : ℝ) + 1))) ≤
        6 * ((L : ℝ) + 1) * (2 : ℝ) ^ (L - q) := by
      calc (Vp N : ℝ) * (2 * ((Ep N : ℝ) * Hs + 2 * ((X : ℝ) + 1)))
          ≤ (Vp N : ℝ) * (6 * ((L : ℝ) + 1) * (2 : ℝ) ^ b) := mul_le_mul_of_nonneg_left hSb hV0
        _ = 6 * ((L : ℝ) + 1) * ((Vp N : ℝ) * (2 : ℝ) ^ b) := by ring
        _ ≤ 6 * ((L : ℝ) + 1) * (2 : ℝ) ^ (L - q) := by
            apply mul_le_mul_of_nonneg_left e1; positivity
    have hLq0 : (0 : ℝ) < (2 : ℝ) ^ (L - q) := by positivity
    have hm' : (0 : ℝ) ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ (L - q) := by positivity
    have : 4 * ((Tp N : ℝ) + 1 + Vp N * (2 * ((Ep N : ℝ) * Hs + 2 * ((X : ℝ) + 1)))) ≤
        (8 + 24 * ((L : ℝ) + 1)) * (2 : ℝ) ^ (L - q) := by nlinarith [hT, hVS, e2, hm', hLq0]
    have h5 : (8 + 24 * ((L : ℝ) + 1)) * (2 : ℝ) ^ (L - q) < (2 : ℝ) ^ L := by
      calc (8 + 24 * ((L : ℝ) + 1)) * (2 : ℝ) ^ (L - q) < (2 : ℝ) ^ q * (2 : ℝ) ^ (L - q) :=
            mul_lt_mul_of_pos_right hpoly hLq0
        _ = (2 : ℝ) ^ L := by rw [mul_comm, e3]
    linarith
  · -- H5: exponents 7L/10 + L/10 ≤ 4L/5 and 4L/5 + q ≤ 21L/25
    have e1 : ((Dp N : ℕ) : ℝ) * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ t := by
      unfold Dp; push_cast; rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have e3 : (2 : ℝ) ^ t * (2 : ℝ) ^ q ≤ ((Hp N : ℕ) : ℝ) := by
      unfold Hp; push_cast; rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hD0 : (0 : ℝ) ≤ (Dp N : ℝ) := Nat.cast_nonneg _
    have hDS : (Dp N : ℝ) * (2 * ((Ep N : ℝ) * Hs + 2 * ((X : ℝ) + 1))) ≤ 6 * ((L : ℝ) + 1) * (2 : ℝ) ^ t := by
      calc (Dp N : ℝ) * (2 * ((Ep N : ℝ) * Hs + 2 * ((X : ℝ) + 1)))
          ≤ (Dp N : ℝ) * (6 * ((L : ℝ) + 1) * (2 : ℝ) ^ b) := mul_le_mul_of_nonneg_left hSb hD0
        _ = 6 * ((L : ℝ) + 1) * ((Dp N : ℝ) * (2 : ℝ) ^ b) := by ring
        _ ≤ 6 * ((L : ℝ) + 1) * (2 : ℝ) ^ t := by
            apply mul_le_mul_of_nonneg_left e1; positivity
    have h2t : (0 : ℝ) ≤ (2 : ℝ) ^ t := by positivity
    have hm : (0 : ℝ) ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ t := by positivity
    have : (Tp N : ℝ) + 1 + Dp N * (2 * ((Ep N : ℝ) * Hs + 2 * ((X : ℝ) + 1))) ≤
        (8 + 24 * ((L : ℝ) + 1)) * (2 : ℝ) ^ t := by nlinarith [hT, hDS, hm, h2t]
    have h6 : (8 + 24 * ((L : ℝ) + 1)) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ q := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpoly.le h2t
    linarith

theorem tau_eventually : ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 → ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 →
    m.divisors.card ≤ τp N := by
  obtain ⟨L0, hL0⟩ := ev_poly (2 ^ (800 * 2 ^ 800)) (800 * 2 ^ 800)
  exact ⟨2 ^ (L0 + 400), fun N hN => tau_at L0 hL0 N hN⟩

/-- (H4) and (H5) for every `X < b`. `Sb = 2 (E · Hs + 2 (X + 1))`. -/
theorem H45_eventually : ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 → ∀ X : ℕ, X < bp N →
    4 * ((Tp N : ℝ) + 1 + Vp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1)))) < N ∧
    (Tp N : ℝ) + 1 + Dp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1))) ≤ Hp N := by
  obtain ⟨q0, hq0⟩ := ev_poly 700 1
  exact ⟨2 ^ (50 * q0 + 100), fun N hN => H45_at q0 hq0 N hN⟩

/-- All the numerical hypotheses of `theoremF_core` at once, for all large `N`. -/
theorem sizes_eventually : ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 →
    (1 ≤ Tp N ∧ Tp N ≤ N ∧ τp N * Hp N ≤ Vp N ∧ 1 ≤ Dp N ∧ Vp N ≤ N + 1 ∧ Dp N ≤ N + 2) ∧
    2 * (((N + 1) / (Hp N + 1)) * ((N + 1) / Dp N + 1)) ^ 2 + 2 ≤ N ∧
    (0 ≤ ηp N ∧ ηp N ≤ 1 / 2 ∧ ηp N / (1 - ηp N) * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t ≤ 1 / 2) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → m.divisors.card ≤ τp N) ∧
    (∀ X : ℕ, X < bp N →
      4 * ((Tp N : ℝ) + 1 + Vp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1)))) < N ∧
      (Tp N : ℝ) + 1 + Dp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1))) ≤ Hp N) := by
  obtain ⟨a, ha⟩ := basic_eventually
  obtain ⟨b, hb⟩ := hbig_eventually
  obtain ⟨c, hc⟩ := tau_eventually
  obtain ⟨d, hd⟩ := H45_eventually
  refine ⟨max (max a b) (max c d), fun N hN => ⟨ha N (by omega), hb N (by omega), eta_eventually N,
    hc N (by omega), hd N (by omega)⟩⟩


/-! ### Explicit thresholds -/

/-- `700 (q+1) + 700 ≤ 2^q` for `q ≥ 14`. -/
lemma ev700 : ∀ ℓ ≥ 14, 700 * (ℓ + 1) ^ 1 + 700 ≤ 2 ^ ℓ := by
  intro ℓ hℓ
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ ℓ hℓ ih =>
    have h14 : 2 ^ 14 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [pow_succ 2 ℓ]; rw [pow_one] at ih ⊢; omega

/-- (H4), (H5) for `N ≥ 2^800`. -/
theorem H45_explicit (N : ℕ) (hN : 2 ^ 800 ≤ N) : ∀ X : ℕ, X < bp N →
    4 * ((Tp N : ℝ) + 1 + Vp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1)))) < N ∧
    (Tp N : ℝ) + 1 + Dp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1))) ≤ Hp N :=
  H45_at 14 ev700 N (by norm_num; exact hN)

/-! The explicit overall threshold is `2^(2^1626 + 400)`. (Divisor bound: `τ(m)^800 ≤ (log₂ m + 1)^C · m` with
`C = 800 · 2^800`; the polylog comparison `2^C (ℓ+1)^C + 2^C ≤ 2^ℓ` holds for `ℓ + 1 ≥ 2^(2·812 + 2)` since
`C + C + 4 ≤ 2^812`.) The huge constants are never evaluated: `2^800` is generalised before any arithmetic. -/

lemma two_pow_tower_ge (x : ℕ) (hx : 9 ≤ x) : 2 ^ 800 ≤ 2 ^ (2 ^ x + 400) := by
  apply Nat.pow_le_pow_right (by norm_num)
  have : 2 ^ 9 ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have h9 : (2 : ℕ) ^ 9 = 512 := by norm_num
  omega

lemma Nsizes_ge : 2 ^ 800 ≤ 2 ^ (2 ^ 1626 + 400) := two_pow_tower_ge 1626 (by norm_num)

lemma Ctau_le : 800 * 2 ^ 800 + 800 * 2 ^ 800 + 4 ≤ 2 ^ 812 := by
  have e : (2 : ℕ) ^ 812 = 2 ^ 800 * 4096 := by rw [show 812 = 800 + 12 by rfl, pow_add]; norm_num
  rw [e]
  generalize hA : 2 ^ 800 = A
  have h : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  omega

/-- The divisor bound `τ(m) ≤ 2^(L/200)` for `m ≤ N+1`, for `N ≥ 2^(2^1626 + 400)`. -/
theorem tau_explicit (N : ℕ) (hN : 2 ^ (2 ^ 1626 + 400) ≤ N) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → m.divisors.card ≤ τp N := by
  apply tau_at (2 ^ 1626) _ N hN
  clear hN
  intro ℓ hℓ
  have hCle := Ctau_le
  generalize 800 * 2 ^ 800 = C at hCle ⊢
  have hL : 2 ^ (2 * 812 + 2) ≤ ℓ + 1 := by
    have : 2 ^ (2 * 812 + 2) = 2 ^ 1626 := by norm_num
    rw [this]; omega
  exact Explicit.poly_le_two_pow' (2 ^ C) C C 812 ℓ le_rfl hCle hL

/-- **All numerical hypotheses of `theoremF_core`, explicitly**: for every `N ≥ 2^(2^1626 + 400)`. -/
theorem sizes_explicit (N : ℕ) (hN : 2 ^ (2 ^ 1626 + 400) ≤ N) :
    (1 ≤ Tp N ∧ Tp N ≤ N ∧ τp N * Hp N ≤ Vp N ∧ 1 ≤ Dp N ∧ Vp N ≤ N + 1 ∧ Dp N ≤ N + 2) ∧
    2 * (((N + 1) / (Hp N + 1)) * ((N + 1) / Dp N + 1)) ^ 2 + 2 ≤ N ∧
    (0 ≤ ηp N ∧ ηp N ≤ 1 / 2 ∧ ηp N / (1 - ηp N) * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t ≤ 1 / 2) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → m.divisors.card ≤ τp N) ∧
    (∀ X : ℕ, X < bp N →
      4 * ((Tp N : ℝ) + 1 + Vp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1)))) < N ∧
      (Tp N : ℝ) + 1 + Dp N * (2 * (Ep N * ∑ t ∈ Icc 2 (N + 1), (1 : ℝ) / t + 2 * ((X : ℝ) + 1))) ≤ Hp N) := by
  have h800 : 2 ^ 800 ≤ N := le_trans Nsizes_ge hN
  have htau := tau_explicit N hN
  clear hN
  have h200 : 2 ^ 200 ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) h800
  refine ⟨?_, ?_, eta_eventually N, htau, H45_explicit N h800⟩
  · -- basic_eventually's proof uses the witness 2^200
    have hL : 200 ≤ Lg N := Nat.le_log_of_pow_le (by norm_num) h200
    have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow h200
    have h2L : 2 ^ Lg N ≤ N := two_pow_Lg_le hN1
    have pw : ∀ e, e ≤ Lg N → 2 ^ e ≤ N := fun e he => le_trans (Nat.pow_le_pow_right (by norm_num) he) h2L
    refine ⟨Nat.one_le_two_pow, pw _ (by omega), ?_, Nat.one_le_two_pow, ?_, ?_⟩
    · unfold τp Hp Vp; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · have := pw (17 * Lg N / 20) (by omega); unfold Vp; omega
    · have := pw (7 * Lg N / 10) (by omega); unfold Dp; omega
  · exact hbig_at N h200

end FactorCounting.NT.Sizes

#print axioms FactorCounting.NT.Sizes.sizes_eventually
#print axioms FactorCounting.NT.Sizes.sizes_explicit
