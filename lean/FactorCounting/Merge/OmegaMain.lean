import FactorCounting.Merge.OmegaRank
import FactorCounting.NT.Density
import FactorCounting.NT.Sizes

/-!
# The Ω-world theorem (Theorem M with `Y = 1`; notes/05 §14, refereed in notes/06 Part 9.3)

* `sweep`: for `N ≥ 2^4000`, `N ≤ 4 · Kc N (Kd N - 1) + 1`. Proof: a time `i < N` lies either in a low class
  (`cl i < K`, at most `Kc N (K-1)` times), or in a high class `k ∈ [K, log₂ N + 1]` and then either its
  successor is low (again at most `Kc N (K-1)` times) or it is an own visit of class `k` whose output
  `om (i+1) = Kc i k` has `Ω ≥ K`. Own visits of one class have distinct outputs (the counter increases), and all
  outputs lie in `[1, N+1]`, so each high class contributes at most `#{m ≤ N+1 : Ω m ≥ K} ≤ (N+1)/(4(log₂N+1))`
  (`NT.density_at`). There are at most `log₂ N + 2` high classes, so they contribute at most `(N+1)/2`.
  (The crude summation of notes/05 §14 step 3 with `η = 1/(4(log₂ N + 1))`; no `P(c)` recursion is needed.)
* `omega_primes_recur` (**OmegaPrimesRecur**): infinitely many terms are prime. Otherwise the low-class bound
  `Kc N K ≤ (4L+1)^K (Tp+10)` (OmegaRank) with `K = Kd N = O(log log N)` contradicts `sweep`.
* `omega_all` (**OmegaAll**): every positive integer occurs (the `i`-th prime visit outputs `2 + i`).
-/

namespace FactorCounting.Merge

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega

/-- Own visits of one class have strictly increasing outputs. -/
lemma own_strict {i i' k : ℕ} (hii' : i < i') (hi : cl i = k) (hi' : cl i' = k) :
    om (i + 1) < om (i' + 1) := by
  rw [om_succ, om_succ, hi, hi']
  obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := ⟨i' - 1, by omega⟩
  rw [Kc_succ, if_pos (by omega)]
  have := Kc_mono k (show i ≤ j by omega)
  omega

lemma Ed_le (N : ℕ) (hN : 1 ≤ N) : NT.Ed N ≤ N + 1 := by
  unfold NT.Ed
  have : 2 ^ (Nat.log 2 N / 100) ≤ 2 ^ (Nat.log 2 N) := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
  have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  omega

/-- **The sweep.** -/
theorem sweep (N : ℕ) (hN : 2 ^ 4000 ≤ N) : N ≤ 4 * Kc N (NT.Kd N - 1) + 1 := by
  classical
  set K := NT.Kd N
  set ℓ := Nat.log 2 N
  set V := Kc N (K - 1)
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hℓ : 1 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_le_pow_right (by norm_num)
    (by norm_num : 1 ≤ 4000)) hN)
  have hK : 1 ≤ K := by
    have h2 : 2 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_le_pow_right (by norm_num)
      (by norm_num : 2 ≤ 4000)) hN)
    have : 1 ≤ Nat.log 2 ℓ := Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
    show 1 ≤ 200 * (40 * Nat.log 2 ℓ); omega
  -- the integers with many prime factors in [1, N+1]
  set Dset := ((Ioc 0 (0 + (N + 1))).filter (fun m => K ≤ Ω m))
  have hD : 4 * (ℓ + 1) * Dset.card ≤ N + 1 :=
    NT.density_at N hN 0 (N + 1) (by omega) (Ed_le N hN1)
  -- times
  set T := Finset.range N
  set low := T.filter (fun i => cl i < K)
  set lowsucc := T.filter (fun i => K ≤ cl i ∧ cl (i + 1) < K)
  set high := T.filter (fun i => K ≤ cl i ∧ K ≤ cl (i + 1))
  have hsplit : T.card ≤ low.card + lowsucc.card + high.card := by
    have : T ⊆ low ∪ lowsucc ∪ high := by
      intro i hi
      simp only [low, lowsucc, high, mem_union, mem_filter]
      by_cases h1 : cl i < K
      · left; left; exact ⟨hi, h1⟩
      · by_cases h2 : cl (i + 1) < K
        · left; right; exact ⟨hi, by omega, h2⟩
        · right; exact ⟨hi, by omega, by omega⟩
    exact (card_le_card this).trans ((card_union_le _ _).trans (by
      have := card_union_le low lowsucc; omega))
  have hlow : low.card ≤ V := by
    apply card_le_card
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    have := Finset.mem_range.mp hi1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have hlowsucc : lowsucc.card ≤ V := by
    have : lowsucc.card ≤ ((Finset.range (N + 1)).filter (fun j => cl j ≤ K - 1)).card := by
      refine card_le_card_of_injOn (fun i => i + 1) (fun i hi => ?_) (fun a _ b _ h => by simpa using h)
      obtain ⟨hi1, hi2, hi3⟩ := Finset.mem_filter.mp hi
      have := Finset.mem_range.mp hi1
      beta_reduce
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    exact this
  -- high: fibre over the class
  set B := Nat.log 2 (N + 1)
  have hB : B ≤ ℓ + 1 := by
    have h1 : N + 1 < 2 ^ (ℓ + 2) := by
      have h0 : N < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      have e : 2 ^ (ℓ + 2) = 2 * 2 ^ (ℓ + 1) := by rw [pow_succ]; ring
      omega
    have := Nat.log_lt_of_lt_pow (by omega) h1
    omega
  have hhigh : high.card ≤ (B + 1) * Dset.card := by
    rw [card_eq_sum_card_fiberwise (f := cl) (t := Finset.range (B + 1))]
    · calc ∑ k ∈ Finset.range (B + 1), (high.filter (fun i => cl i = k)).card
          ≤ ∑ _k ∈ Finset.range (B + 1), Dset.card := by
            apply sum_le_sum
            intro k _
            refine card_le_card_of_injOn (fun i => om (i + 1)) (fun i hi => ?_) (fun a ha b hb h => ?_)
            · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
              obtain ⟨hi3, -, hi4⟩ := Finset.mem_filter.mp hi1
              have := Finset.mem_range.mp hi3
              have := om_le (i + 1)
              beta_reduce
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨om_pos _, by omega⟩, hi4⟩
            · have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
              have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
              · have := own_strict hlt ha' hb'; simp only at h; omega
              · have := own_strict hlt hb' ha'; simp only at h; omega
        _ = (B + 1) * Dset.card := by simp
    · intro i hi
      have hi1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      apply Finset.mem_range.mpr
      have := cl_le_log i
      have : Nat.log 2 (i + 1) ≤ B := Nat.log_mono_right (by omega)
      omega
  have hT : T.card = N := Finset.card_range N
  -- (B+1) Dset ≤ (N+1)/2
  have hBD : 2 * ((B + 1) * Dset.card) ≤ N + 1 := by
    have h1 : 2 * ((B + 1) * Dset.card) ≤ 4 * (ℓ + 1) * Dset.card := by
      have : 2 * (B + 1) ≤ 4 * (ℓ + 1) := by omega
      calc 2 * ((B + 1) * Dset.card) = (2 * (B + 1)) * Dset.card := by ring
        _ ≤ 4 * (ℓ + 1) * Dset.card := Nat.mul_le_mul_right _ this
    omega
  omega

/-- The growth comparison: `4 (4L+1)^{Kd N} (Tp + 10) + 1 < N` for large `N`, with `L = log₂ (N+1) + 1`. -/
lemma growth (Tp : ℕ) : ∃ N0, ∀ N ≥ N0,
    4 * ((4 * (Nat.log 2 (N + 1) + 1) + 1) ^ NT.Kd N * (Tp + 10)) + 1 < N := by
  obtain ⟨t0, ht0⟩ := NT.Sizes.ev_poly (32000 + Tp + 14) 2
  refine ⟨2 ^ 2 ^ (t0 + 1), fun N hN => ?_⟩
  set ℓ := Nat.log 2 N
  set t := Nat.log 2 ℓ
  have hℓ : 2 ^ (t0 + 1) ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hN
  have ht : t0 + 1 ≤ t := Nat.le_log_of_pow_le (by norm_num) hℓ
  have hℓ0 : ℓ ≠ 0 := by have := Nat.one_le_two_pow (n := t0 + 1); omega
  have hℓt : ℓ < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have h2t : 2 ^ t ≤ ℓ := Nat.pow_log_le_self 2 hℓ0
  have hN0 : N ≠ 0 := by intro h; simp [ℓ, h] at hℓ0
  have h2ℓ : 2 ^ ℓ ≤ N := Nat.pow_log_le_self 2 hN0
  -- log₂ (N+1) ≤ ℓ + 1
  have hB : Nat.log 2 (N + 1) ≤ ℓ + 1 := by
    have h1 : N + 1 < 2 ^ (ℓ + 2) := by
      have h0 : N < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      have e : 2 ^ (ℓ + 2) = 2 * 2 ^ (ℓ + 1) := by rw [pow_succ]; ring
      omega
    have := Nat.log_lt_of_lt_pow (by omega) h1
    omega
  have hbase : 4 * (Nat.log 2 (N + 1) + 1) + 1 ≤ 2 ^ (t + 4) := by
    have : 2 ^ (t + 4) = 2 ^ (t + 1) * 8 := by rw [show t + 4 = (t + 1) + 3 by omega, pow_add]; norm_num
    have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    omega
  have hK : NT.Kd N = 8000 * t := by unfold NT.Kd NT.jd; ring
  have hpow : (4 * (Nat.log 2 (N + 1) + 1) + 1) ^ NT.Kd N ≤ 2 ^ ((t + 4) * (8000 * t)) := by
    rw [hK, pow_mul (2 : ℕ) (t + 4) (8000 * t)]; exact Nat.pow_le_pow_left hbase _
  have hTp : Tp + 10 ≤ 2 ^ (Tp + 10) := (Nat.lt_two_pow_self).le
  set e := (t + 4) * (8000 * t) + (Tp + 10) + 2
  have hpoly := ht0 t (by omega)
  have he : e + 1 ≤ 2 ^ t := by
    have h1 : (t + 4) * (8000 * t) ≤ 32000 * (t + 1) ^ 2 := by nlinarith
    have h2 : 32000 * (t + 1) ^ 2 + Tp + 14 ≤ (32000 + Tp + 14) * (t + 1) ^ 2 + (32000 + Tp + 14) := by
      have : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    omega
  calc 4 * ((4 * (Nat.log 2 (N + 1) + 1) + 1) ^ NT.Kd N * (Tp + 10)) + 1
      ≤ 4 * (2 ^ ((t + 4) * (8000 * t)) * 2 ^ (Tp + 10)) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hpow hTp)) 1
    _ = 2 ^ e + 1 := by
        simp only [e]; rw [pow_add, pow_add, pow_add]; ring
    _ < 2 ^ (e + 1) := by
        have h1 : 2 ^ (e + 1) = 2 ^ e * 2 := pow_succ 2 e
        have h2 : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by simp only [e]; omega)
        rw [h1]; linarith
    _ ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by norm_num) he
    _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) h2t
    _ ≤ N := h2ℓ

/-- **Infinitely many terms of the Ω-world are prime.** -/
theorem omega_primes_recur : OmegaPrimesRecur := by
  intro Tp
  by_contra hcon
  push Not at hcon
  have hCF : ∀ n > Tp, ¬ (om n).Prime := fun n hn hp => hcon n hn hp
  obtain ⟨N0, hN0⟩ := growth Tp
  set N := max N0 (2 ^ 4000)
  have hsw := sweep N (le_max_right _ _)
  have hg := hN0 N (le_max_left _ _)
  set L := Nat.log 2 (N + 1) + 1
  have hNL : N + 1 ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by norm_num) (N + 1)).le
  have hlow := low_bound hCF hNL (NT.Kd N - 1)
  have hmono : (4 * L + 1) ^ (NT.Kd N - 1) ≤ (4 * L + 1) ^ NT.Kd N :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have : (4 * L + 1) ^ (NT.Kd N - 1) * (Tp + 10) ≤ (4 * L + 1) ^ NT.Kd N * (Tp + 10) :=
    Nat.mul_le_mul_right _ hmono
  omega

lemma Kc_one_one : Kc 1 1 = 2 := by
  rw [Kc_succ, Kc_zero, if_pos (by rw [cl_one]; omega)]

/-- The class-1 counter is unbounded. -/
lemma Kc_one_unbounded : ∀ M, ∃ N, M ≤ Kc N 1 := by
  intro M
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hn, hp⟩ := omega_primes_recur N
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    refine ⟨j + 1, ?_⟩
    have hcl : cl (j + 1) ≤ 1 := by
      unfold cl; rw [cardFactors_eq_one_iff_prime.mpr hp]
    rw [Kc_succ, if_pos hcl]
    have := Kc_mono 1 (show N ≤ j by omega)
    omega

/-- **Every positive integer occurs in the Ω-world.** -/
theorem omega_all : OmegaAll := by
  intro m hm
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h3
  · exact ⟨0, om_zero⟩
  · refine ⟨2, ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, om_succ, cl_one]
    rw [Kc_succ, Kc_zero, if_pos (by rw [cl_one])]
  · obtain ⟨N, hN⟩ := Kc_one_unbounded m
    have hN1 : 1 ≤ N := by
      by_contra h
      have : N = 0 := by omega
      rw [this, Kc_zero] at hN; omega
    obtain ⟨t, ht1, htN, hcl, hKt⟩ := Kc_hit (k := 1) (s := 1) (N := N) (y := m) hN1
      (by rw [Kc_one_one]; omega) hN
    have hcl1 : cl t = 1 := by have := cl_pos (n := t) (by omega); omega
    exact ⟨t + 1, by rw [om_succ, hcl1, hKt]⟩

end FactorCounting.Merge
