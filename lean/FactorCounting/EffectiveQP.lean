import FactorCounting.EffDensity
import FactorCounting.Effective

/-!
# Theorem H″ with an elementary sieve (notes/04 §32.2): many 3s in every long window

Parameters, all functions of `T` only:
`m = log₂ T + 1`, `ℓ = log₂ m + 1`, `r = 2(42 + 24ℓ) - 1` (odd), `B = 4 e^12 m^12`, `κ = ⌈8B⌉`, `A = 4κ + 4`,
`H₀ = ⌈max(4B(2^m+1)^r, 16 B T)⌉`.

* `win_mult`: if `16 B · #3s in (T, N+2] ≤ T`, then every `v ≥ 2` satisfies `winH T N v ≤ H₀ (A Ω v)^{Ω v}`.
* `succ_le`, `count_small`: successor bound `V` for low-`Ω` window terms; `#{t ∈ (T,N] : F t ≤ V} ≤ V H₀ (A L)^L`.
* `many_threes` (**Theorem H″, elementary**): if `N ≥ NF` and `QT T (Kd N) < 2^(log₂ N/10)`, then
  `T < 16 B · #{3s at times in (T, N+2]}`.
* `QT_le`, `H0T_le`, `AT_le`, `E_bound`: `QT ≤ 2^E` with `E ≤ 9000 (λ+1)² g + 2^25 (λ+1)³` for `T = 2^g`.
* `m3_quasipoly` (**growth law**): for `N ≥ NF` with `λ = log₂ log₂ N ≥ 40·2^33`,
  `2^(log₂ N / (200000 (λ+1)²)) < 2^(36+12λ) · m3(N+2)`, i.e. `m3(N) ≥ N^{c/(log log N)²}`.
  The only sieve input is the elementary `NT.brun_lower`; nothing is cited.
-/

namespace FactorCounting.QP

open ArithmeticFunction Finset NT
open scoped ArithmeticFunction.Omega

def mT (T : ℕ) : ℕ := Nat.log 2 T + 1
def ellT (T : ℕ) : ℕ := Nat.log 2 (mT T) + 1
def sT (T : ℕ) : ℕ := 42 + 24 * ellT T
def rT (T : ℕ) : ℕ := 2 * sT T - 1
noncomputable def BT (T : ℕ) : ℝ := Bm (mT T)
noncomputable def κT (T : ℕ) : ℕ := ⌈8 * BT T⌉₊
noncomputable def AT (T : ℕ) : ℕ := 4 * κT T + 4
noncomputable def H0T (T : ℕ) : ℕ :=
  ⌈max (4 * BT T * ((2 : ℝ) ^ mT T + 1) ^ rT T) (16 * BT T * T)⌉₊

lemma mT_pos (T : ℕ) : 1 ≤ mT T := by unfold mT; omega

lemma T_lt_two_pow_mT (T : ℕ) : T < 2 ^ mT T := Nat.lt_pow_succ_log_self (by norm_num) T

lemma mT_lt (T : ℕ) : mT T < 2 ^ ellT T := Nat.lt_pow_succ_log_self (by norm_num) _

lemma rT_odd (T : ℕ) : Odd (rT T) := ⟨sT T - 1, by unfold rT sT; omega⟩

lemma exp12_le : Real.exp 12 ≤ 2 ^ 18 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 12 ≤ (2.7182818286 : ℝ) ^ 12 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h.le 12
    _ ≤ 2 ^ 18 := by norm_num

/-- `B ≤ 2^(20 + 12ℓ)`. -/
lemma BT_le (T : ℕ) : BT T ≤ 2 ^ (20 + 12 * ellT T) := by
  unfold BT Bm
  have hm : ((mT T : ℕ) : ℝ) ^ 12 ≤ (2 : ℝ) ^ (12 * ellT T) := by
    rw [pow_mul']
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (mT_lt T).le
  have he := exp12_le
  calc 4 * Real.exp 12 * ((mT T : ℕ) : ℝ) ^ 12 ≤ 4 * 2 ^ 18 * (2 : ℝ) ^ (12 * ellT T) := by
        gcongr
    _ = 2 ^ (20 + 12 * ellT T) := by rw [pow_add]; ring

lemma BT_pos (T : ℕ) : 0 < BT T := Bm_pos (mT_pos T)

/-- The Rankin-tail condition of `brun_lower`. -/
lemma htail (T : ℕ) : (2 / 3 : ℝ) ^ (rT T + 1) * BT T ^ 2 ≤ 1 / 2 := by
  have hr : rT T + 1 = 2 * sT T := by unfold rT sT; omega
  rw [hr, pow_mul]
  have h49 : ((2 : ℝ) / 3) ^ 2 ≤ 1 / 2 := by norm_num
  have h1 : (((2 : ℝ) / 3) ^ 2) ^ sT T ≤ (1 / 2) ^ sT T := pow_le_pow_left₀ (by positivity) h49 _
  have hB := BT_le T
  have hB0 := (BT_pos T).le
  have h2 : BT T ^ 2 ≤ (2 : ℝ) ^ (40 + 24 * ellT T) := by
    calc BT T ^ 2 ≤ ((2 : ℝ) ^ (20 + 12 * ellT T)) ^ 2 := pow_le_pow_left₀ hB0 hB 2
      _ = 2 ^ (40 + 24 * ellT T) := by rw [← pow_mul]; congr 1; ring
  have h3 : ((1 : ℝ) / 2) ^ sT T * (2 : ℝ) ^ (40 + 24 * ellT T) = 1 / 4 := by
    unfold sT
    rw [one_div_pow, show 42 + 24 * ellT T = 2 + (40 + 24 * ellT T) by ring, pow_add]
    field_simp; norm_num
  calc (((2 : ℝ) / 3) ^ 2) ^ sT T * BT T ^ 2 ≤ (1 / 2) ^ sT T * (2 : ℝ) ^ (40 + 24 * ellT T) := by
        gcongr
    _ = 1 / 4 := h3
    _ ≤ 1 / 2 := by norm_num

lemma H0T_ge (T : ℕ) : 4 * BT T * ((2 : ℝ) ^ mT T + 1) ^ rT T ≤ H0T T :=
  (le_max_left _ _).trans (Nat.le_ceil _)

lemma H0T_ge' (T : ℕ) : 16 * BT T * T ≤ H0T T :=
  (le_max_right _ _).trans (Nat.le_ceil _)

/-- **Multiplicity in a window with few 3s.** -/
theorem win_mult {T N : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N)
    (hfew : 16 * BT T * (threesIn T (N + 1)).card ≤ T) :
    ∀ v, 2 ≤ v → winH T N v ≤ H0T T * (AT T * Ω v) ^ (Ω v) := by
  classical
  obtain ⟨W, hWc, hWp, hcov⟩ := localised_count (T := T) (N := N + 1) hT
  have hW : ∀ w ∈ W, T < w := fun w hw => (hWp w hw).1
  have hWcR : 16 * BT T * W.card ≤ T := by
    have : (W.card : ℝ) ≤ (threesIn T (N + 1)).card := by exact_mod_cast hWc
    have := BT_pos T
    nlinarith
  have hnf : ∀ t, T < t → t ≤ N + 1 → ¬ Free (mT T) W (F t) := by
    intro t h1 h2 hfree
    rcases hcov t h1 h2 with ⟨p, hp, hpd, hpT⟩ | ⟨w, hw, hwd⟩
    · have : p ∈ primesUpTo (mT T) :=
        mem_primesUpTo.mpr ⟨le_trans hpT (T_lt_two_pow_mT T).le, hp⟩
      exact hfree.1 p this hpd
    · exact hfree.2 w hw hwd
  have hH₀' : 16 * Bm (mT T) * W.card ≤ H0T T := by
    have h1 := H0T_ge' T
    have : (W.card : ℝ) ≤ T := by
      have := hWcR; have hB := BT_pos T
      have : (1 : ℝ) ≤ 16 * BT T := by
        have : (1 : ℝ) ≤ BT T := by
          unfold BT Bm
          have : (1 : ℝ) ≤ ((mT T : ℕ) : ℝ) ^ 12 := one_le_pow₀ (by exact_mod_cast mT_pos T)
          have : (1 : ℝ) ≤ Real.exp 12 := Real.one_le_exp (by norm_num)
          nlinarith
        linarith
      nlinarith
    unfold BT at h1
    have hB := BT_pos T; unfold BT at hB
    nlinarith
  have hrec : ∀ v, 2 ≤ v → winH T N v ≤ κT T * ∑ e ∈ v.divisors.filter (fun e => 1 < e ∧ e < v),
      winH T N e + H0T T := by
    intro v hv
    have := winH_le (mT_pos T) (rT_odd T) (htail T) hT hTN hv W hW (by unfold BT at hWcR; exact hWcR)
      hnf (H0T T) (H0T_ge T) hH₀'
    rw [winP_eq_sum (by omega)] at this
    exact this
  exact mult_of_rec (winH T N) (κT T) (H0T T) hrec

/-! ## Successor bound and small-term count -/

lemma winH_mono {T n N : ℕ} (v : ℕ) (hnN : n ≤ N) : winH T n v ≤ winH T N v := by
  unfold winH
  exact card_le_card fun t ht => by
    simp only [mem_filter, mem_Ico] at ht ⊢; exact ⟨⟨ht.1.1, by omega⟩, ht.2⟩

lemma pow_self_mono {A j K : ℕ} (hA : 1 ≤ A) (hj : j ≤ K) : (A * j) ^ j ≤ (A * K) ^ K := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [mul_zero, pow_zero]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · exact Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hK)
  calc (A * j) ^ j ≤ (A * K) ^ j := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hj) _
    _ ≤ (A * K) ^ K := Nat.pow_le_pow_right (by nlinarith) hj

lemma AT_pos (T : ℕ) : 1 ≤ AT T := by unfold AT; omega

/-- **Successor bound in a window with few 3s.** -/
theorem succ_le {T N n K : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N)
    (hfew : 16 * BT T * (threesIn T (N + 1)).card ≤ T) (hTn : T < n) (hnN : n ≤ N)
    (hK : Ω (F n) < K) :
    F (n + 1) ≤ 2 + 2 ^ K * (T + 1 + H0T T * (AT T * K) ^ K) := by
  have hmult := win_mult hT hTN hfew
  rw [F_succ_two_add (by omega)]
  set x := F n
  have hx : x ≠ 0 := (F_pos n).ne'
  have hterm : ∀ d ∈ x.divisors.erase 1, occ n d ≤ T + 1 + H0T T * (AT T * K) ^ K := by
    intro d hd
    rw [mem_erase, Nat.mem_divisors] at hd
    have hd2 : 2 ≤ d := by
      have := Nat.pos_of_dvd_of_pos hd.2.1 (Nat.pos_of_ne_zero hx); omega
    rw [occ_eq_add_winH d (show T ≤ n by omega)]
    have h1 := occ_le_succ T d
    have h2 := (winH_mono (T := T) d hnN).trans (hmult d hd2)
    have hΩ : Ω d ≤ K := by
      have : Ω d ≤ Ω x := by
        rcases eq_or_ne d x with rfl | hne
        · exact le_rfl
        · exact (cardFactors_lt_of_dvd hx hd.2.1 hne).le
      omega
    have h3 : H0T T * (AT T * Ω d) ^ (Ω d) ≤ H0T T * (AT T * K) ^ K :=
      Nat.mul_le_mul_left _ (pow_self_mono (AT_pos T) hΩ)
    omega
  have hsum := sum_le_sum hterm
  rw [sum_const, smul_eq_mul] at hsum
  have hτ : (x.divisors.erase 1).card ≤ 2 ^ K := by
    refine card_erase_le.trans ((card_divisors_le_two_pow_cardFactors hx).trans ?_)
    exact Nat.pow_le_pow_right (by norm_num) hK.le
  have := Nat.mul_le_mul_right (T + 1 + H0T T * (AT T * K) ^ K) hτ
  omega

/-- **Small-term count.** -/
theorem count_small {T N V : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N)
    (hfew : 16 * BT T * (threesIn T (N + 1)).card ≤ T) :
    ((Ioc T N).filter (fun t => F t ≤ V)).card ≤
      V * (H0T T * (AT T * Nat.log 2 V) ^ (Nat.log 2 V)) := by
  classical
  have hmult := win_mult hT hTN hfew
  set L := Nat.log 2 V
  rw [card_eq_sum_card_fiberwise (f := F) (t := Icc 2 V)]
  · have hfib : ∀ v ∈ Icc 2 V, (((Ioc T N).filter (fun t => F t ≤ V)).filter (fun t => F t = v)).card
        ≤ H0T T * (AT T * L) ^ L := by
      intro v hv
      rw [mem_Icc] at hv
      have h1 : (((Ioc T N).filter (fun t => F t ≤ V)).filter (fun t => F t = v)).card ≤ winH T N v := by
        unfold winH
        apply card_le_card; intro t ht
        simp only [mem_filter, mem_Ioc, mem_Ico] at ht ⊢
        exact ⟨⟨by omega, by omega⟩, ht.2⟩
      have hΩ : Ω v ≤ L :=
        (cardFactors_le_log (by omega)).trans (Nat.log_mono_right hv.2)
      exact h1.trans ((hmult v hv.1).trans (Nat.mul_le_mul_left _ (pow_self_mono (AT_pos T) hΩ)))
    refine (sum_le_sum hfib).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simp)
  · intro t ht
    simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq] at ht
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨two_le_F (by omega), ht.2⟩

/-! ## Closing against Theorem F -/

/-- The bound `V` for successors of low-`Ω` window terms. -/
noncomputable def VT (T K : ℕ) : ℕ := 2 + 2 ^ K * (T + 1 + H0T T * (AT T * K) ^ K)

/-- The right-hand side of the closing inequality. -/
noncomputable def QT (T K : ℕ) : ℕ :=
  T + 1 + VT T K * (H0T T * (AT T * Nat.log 2 (VT T K)) ^ (Nat.log 2 (VT T K)))

/-- **Theorem H″ (elementary sieve), conditional form.** If `N` is past the Theorem-F threshold and
`QT T (Kd N) < 2^(log₂ N / 10)`, then more than `T/(16B)` threes occur at times in `(T, N+2]`. -/
theorem many_threes {T N : ℕ} (hT : 1 ≤ T) (hTN : T + 1 ≤ N) (hNF : 2 ^ (2 ^ 1626 + 400) ≤ N)
    (hgrow : QT T (Kd N) < 2 ^ (Nat.log 2 N / 10)) :
    (T : ℝ) < 16 * BT T * (threesIn T (N + 1)).card := by
  classical
  by_contra hcon
  push Not at hcon
  have hF := theoremF_explicit N hNF
  clear hNF
  set K := Kd N
  set S := (Ioc 0 N).filter (fun n => Ω (F n) < K)
  set S' := (Ioo T N).filter (fun n => Ω (F n) < K)
  have hsplit : S ⊆ Icc 1 T ∪ {N} ∪ S' := by
    intro n hn
    simp only [S, S', mem_filter, mem_Ioc, mem_union, mem_Icc, mem_singleton, mem_Ioo] at hn ⊢
    by_cases h1 : n ≤ T
    · left; left; omega
    · by_cases h2 : n = N
      · left; right; exact h2
      · right; exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have hS : S.card ≤ T + 1 + S'.card := by
    have := (card_le_card hsplit).trans (card_union_le _ _)
    have h2 := card_union_le (Icc 1 T) {N}
    simp only [Nat.card_Icc, card_singleton] at h2
    omega
  have hmaps : ∀ n ∈ S', n + 1 ∈ (Ioc T N).filter (fun t => F t ≤ VT T K) := by
    intro n hn
    simp only [S', mem_filter, mem_Ioo] at hn
    simp only [mem_filter, mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, succ_le hT (by omega) hcon hn.1.1 hn.1.2.le hn.2⟩
  have hS' := card_le_card_of_injOn (fun n => n + 1) hmaps (fun a _ b _ h => by simpa using h)
  have hcount := count_small (V := VT T K) hT (by omega) hcon
  have hQ : S.card ≤ QT T K := by unfold QT; omega
  have : 2 ^ (Nat.log 2 N / 10) ≤ QT T K := hF.trans hQ
  omega

/-! ## Bounding `QT` by a power of two -/

lemma add_le_two_pow {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) := by
  have h1 : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega

lemma mul_le_two_pow {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

lemma pow_le_two_pow {x a k : ℕ} (hx : x ≤ 2 ^ a) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

lemma le_two_pow_log (x : ℕ) : x ≤ 2 ^ (Nat.log 2 x + 1) := (Nat.lt_pow_succ_log_self (by norm_num) x).le

/-- **Generic bound.** If `A ≤ 2^α`, `H₀ ≤ 2^η`, `T ≤ 2^τ`, `K ≤ 2^k`, then `QT T K ≤ 2^E` with
`v = K + τ + η + K(α + k) + 4`, `w = log₂ v + 1`, `E = τ + v + η + v(α + w) + 2`. -/
lemma QT_le {T K α η τ k : ℕ} (hA : AT T ≤ 2 ^ α) (hH : H0T T ≤ 2 ^ η) (hT : T ≤ 2 ^ τ)
    (hK : K ≤ 2 ^ k) :
    QT T K ≤ 2 ^ (τ + (K + τ + η + K * (α + k) + 4) + η +
      (K + τ + η + K * (α + k) + 4) * (α + (Nat.log 2 (K + τ + η + K * (α + k) + 4) + 1)) + 2) := by
  set v := K + τ + η + K * (α + k) + 4
  set w := Nat.log 2 v + 1
  -- V ≤ 2^v
  have hAK : (AT T * K) ^ K ≤ 2 ^ ((α + k) * K) := pow_le_two_pow (mul_le_two_pow hA hK)
  have hHAK : H0T T * (AT T * K) ^ K ≤ 2 ^ (η + (α + k) * K) := mul_le_two_pow hH hAK
  have hT1 : T + 1 ≤ 2 ^ (τ + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := τ); omega
  have hsum : T + 1 + H0T T * (AT T * K) ^ K ≤ 2 ^ (τ + 1 + (η + (α + k) * K) + 1) :=
    add_le_two_pow hT1 hHAK
  have hV : VT T K ≤ 2 ^ v := by
    unfold VT
    have h1 : 2 ^ K * (T + 1 + H0T T * (AT T * K) ^ K) ≤ 2 ^ (K + (τ + 1 + (η + (α + k) * K) + 1)) :=
      mul_le_two_pow le_rfl hsum
    have h2 : 2 + 2 ^ K * (T + 1 + H0T T * (AT T * K) ^ K) ≤
        2 ^ (1 + (K + (τ + 1 + (η + (α + k) * K) + 1)) + 1) := add_le_two_pow (by norm_num) h1
    refine h2.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [v]; nlinarith
  -- L ≤ v, L ≤ 2^w
  have hL : Nat.log 2 (VT T K) ≤ v := by
    rcases Nat.eq_zero_or_pos (VT T K) with h0 | hpos
    · rw [h0]; simp
    · exact (Nat.log_mono_right hV).trans (by rw [Nat.log_pow (by norm_num)])
  have hLw : Nat.log 2 (VT T K) ≤ 2 ^ w := hL.trans (le_two_pow_log v)
  have hAL : (AT T * Nat.log 2 (VT T K)) ^ (Nat.log 2 (VT T K)) ≤ 2 ^ ((α + w) * v) :=
    (pow_le_two_pow (mul_le_two_pow hA hLw)).trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ hL))
  have hprod : VT T K * (H0T T * (AT T * Nat.log 2 (VT T K)) ^ (Nat.log 2 (VT T K))) ≤
      2 ^ (v + (η + (α + w) * v)) := mul_le_two_pow hV (mul_le_two_pow hH hAL)
  have hQ := add_le_two_pow hT1 hprod
  unfold QT
  refine hQ.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  nlinarith

/-! ## The parameters `T = 2^g` -/

lemma mT_pow (g : ℕ) : mT (2 ^ g) = g + 1 := by
  unfold mT; rw [Nat.log_pow (by norm_num)]

lemma κT_le (T : ℕ) : κT T ≤ 2 ^ (23 + 12 * ellT T) := by
  unfold κT
  apply Nat.ceil_le.mpr
  have := BT_le T
  push_cast
  calc 8 * BT T ≤ 8 * (2 : ℝ) ^ (20 + 12 * ellT T) := by linarith
    _ = 2 ^ (23 + 12 * ellT T) := by
        rw [show 23 + 12 * ellT T = 3 + (20 + 12 * ellT T) by ring, pow_add (2 : ℝ) 3 (20 + 12 * ellT T)]; norm_num

lemma AT_le (T : ℕ) : AT T ≤ 2 ^ (26 + 12 * ellT T) := by
  have h := κT_le T
  unfold AT
  have e : 2 ^ (26 + 12 * ellT T) = 8 * 2 ^ (23 + 12 * ellT T) := by
    rw [show 26 + 12 * ellT T = 3 + (23 + 12 * ellT T) by ring, pow_add]; norm_num
  have : 1 ≤ 2 ^ (23 + 12 * ellT T) := Nat.one_le_two_pow
  omega

lemma rT_le (T : ℕ) : rT T ≤ 84 + 48 * ellT T := by unfold rT sT; omega

lemma H0T_le (g : ℕ) :
    H0T (2 ^ g) ≤ 2 ^ (24 + 12 * ellT (2 ^ g) + (g + 2) * (84 + 48 * ellT (2 ^ g))) := by
  set ℓ := ellT (2 ^ g)
  set e := 24 + 12 * ℓ + (g + 2) * (84 + 48 * ℓ)
  unfold H0T
  apply Nat.ceil_le.mpr
  have hB := BT_le (2 ^ g)
  have hB0 := (BT_pos (2 ^ g)).le
  rw [mT_pow] at *
  have hr := rT_le (2 ^ g)
  have hr1 : 1 ≤ rT (2 ^ g) := by unfold rT sT; omega
  apply max_le
  · -- 4B(2^m+1)^r ≤ 2^(22+12ℓ) 2^((g+2) r)
    have h1 : ((2 : ℝ) ^ (g + 1) + 1) ^ rT (2 ^ g) ≤ (2 : ℝ) ^ ((g + 2) * rT (2 ^ g)) := by
      rw [pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      have : (1 : ℝ) ≤ 2 ^ (g + 1) := one_le_pow₀ (by norm_num)
      rw [pow_succ 2 (g + 1)]; linarith
    have h2 : (2 : ℝ) ^ ((g + 2) * rT (2 ^ g)) ≤ 2 ^ ((g + 2) * (84 + 48 * ℓ)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hr)
    have h3 : 4 * BT (2 ^ g) ≤ (2 : ℝ) ^ (22 + 12 * ℓ) := by
      calc 4 * BT (2 ^ g) ≤ 4 * (2 : ℝ) ^ (20 + 12 * ℓ) := by linarith
        _ = 2 ^ (22 + 12 * ℓ) := by
          rw [show 22 + 12 * ℓ = 2 + (20 + 12 * ℓ) by ring, pow_add (2 : ℝ) 2 (20 + 12 * ℓ)]; norm_num
    have h4 : (2 : ℝ) ^ (22 + 12 * ℓ) * 2 ^ ((g + 2) * (84 + 48 * ℓ)) ≤ 2 ^ e := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by simp only [e]; omega)
    push_cast
    calc 4 * BT (2 ^ g) * ((2 : ℝ) ^ (g + 1) + 1) ^ rT (2 ^ g)
        ≤ (2 : ℝ) ^ (22 + 12 * ℓ) * 2 ^ ((g + 2) * (84 + 48 * ℓ)) := by
          apply mul_le_mul h3 (h1.trans h2) (by positivity) (by positivity)
      _ ≤ 2 ^ e := h4
  · have h3 : 16 * BT (2 ^ g) ≤ (2 : ℝ) ^ (24 + 12 * ℓ) := by
      calc 16 * BT (2 ^ g) ≤ 16 * (2 : ℝ) ^ (20 + 12 * ℓ) := by linarith
        _ = 2 ^ (24 + 12 * ℓ) := by
          rw [show 24 + 12 * ℓ = 4 + (20 + 12 * ℓ) by ring, pow_add (2 : ℝ) 4 (20 + 12 * ℓ)]; norm_num
    push_cast
    calc 16 * BT (2 ^ g) * (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (24 + 12 * ℓ) * 2 ^ g :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ 2 ^ e := by
          rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num)
          simp only [e]; nlinarith

/-! ## The quasi-polynomial growth law -/

/-- The exponent bound, in terms of `LL = log₂ log₂ N + 1` and `g`. -/
lemma E_bound {g LL Ln ℓ K k : ℕ} (hLL : 1 ≤ LL) (hℓ : ℓ ≤ LL) (hK : K ≤ 8000 * LL) (hk : k ≤ 14 * LL)
    (hgL : g ≤ Ln) (hLLL : LL ≤ Ln) (hLn : Ln < 2 ^ LL) :
    let α := 26 + 12 * ℓ
    let η := 24 + 12 * ℓ + (g + 2) * (84 + 48 * ℓ)
    let v := K + g + η + K * (α + k) + 4
    g + v + η + v * (α + (Nat.log 2 v + 1)) + 2 ≤ 9000 * LL ^ 2 * g + 2 ^ 25 * LL ^ 3 := by
  intro α η v
  have hα : α ≤ 38 * LL := by simp only [α]; omega
  have hη : η ≤ 300 * LL + 132 * LL * g := by
    simp only [η]
    have : (g + 2) * (84 + 48 * ℓ) ≤ (g + 2) * (132 * LL) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hKak : K * (α + k) ≤ 8000 * LL * (52 * LL) := Nat.mul_le_mul hK (by omega)
  have hv : v ≤ 133 * LL * g + 425000 * LL ^ 2 := by
    simp only [v]
    have hg : g ≤ LL * g := Nat.le_mul_of_pos_left _ hLL
    have hLL2 : LL ≤ LL ^ 2 := Nat.le_self_pow (by norm_num) LL
    nlinarith
  -- w ≤ 19 + 2LL
  have hv2 : v < 2 ^ (19 + 2 * LL) := by
    have h1 : 133 * LL * g + 425000 * LL ^ 2 ≤ 2 ^ 19 * Ln ^ 2 := by
      have : LL * g ≤ Ln * Ln := Nat.mul_le_mul hLLL hgL
      have : LL ^ 2 ≤ Ln ^ 2 := Nat.pow_le_pow_left hLLL 2
      nlinarith
    have h2 : Ln ^ 2 < (2 ^ LL) ^ 2 := Nat.pow_lt_pow_left hLn (by norm_num)
    have h3 : 2 ^ 19 * Ln ^ 2 < 2 ^ (19 + 2 * LL) := by
      rw [pow_add, show 2 * LL = LL * 2 by ring, pow_mul]
      exact Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    omega
  have hw : Nat.log 2 v + 1 ≤ 21 * LL := by
    have : Nat.log 2 v < 19 + 2 * LL := Nat.log_lt_of_lt_pow (by omega) hv2
    omega
  have hαw : α + (Nat.log 2 v + 1) ≤ 59 * LL := by omega
  have hvm : v * (α + (Nat.log 2 v + 1)) ≤ (133 * LL * g + 425000 * LL ^ 2) * (59 * LL) :=
    Nat.mul_le_mul hv hαw
  -- normalise to the atoms S = LL^2 g and Tt = LL^3
  have hS1 : LL * g ≤ LL ^ 2 * g := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) LL)
  have hS0 : g ≤ LL ^ 2 * g := Nat.le_mul_of_pos_left _ (by positivity)
  have hT1 : LL ≤ LL ^ 3 := Nat.le_self_pow (by norm_num) LL
  have hT2 : LL ^ 2 ≤ LL ^ 3 := Nat.pow_le_pow_right hLL (by norm_num)
  have hT0 : 1 ≤ LL ^ 3 := Nat.one_le_pow _ _ hLL
  have hv' : v ≤ 133 * (LL ^ 2 * g) + 425000 * LL ^ 3 := by
    have : 133 * LL * g = 133 * (LL * g) := by ring
    omega
  have hη' : η ≤ 300 * LL ^ 3 + 132 * (LL ^ 2 * g) := by
    have : 132 * LL * g = 132 * (LL * g) := by ring
    omega
  have hr' : v * (α + (Nat.log 2 v + 1)) ≤ 7847 * (LL ^ 2 * g) + 25075000 * LL ^ 3 := by
    have e1 : (133 * LL * g + 425000 * LL ^ 2) * (59 * LL) = 7847 * (LL ^ 2 * g) + 25075000 * LL ^ 3 := by
      ring
    omega
  have hgoal : 9000 * LL ^ 2 * g + 2 ^ 25 * LL ^ 3 = 9000 * (LL ^ 2 * g) + 33554432 * LL ^ 3 := by
    norm_num; ring
  rw [hgoal]
  omega

lemma one_le_of_two_pow_le {e N : ℕ} (h : 2 ^ e ≤ N) : 1 ≤ N := le_trans Nat.one_le_two_pow h

/-- **The elementary quasi-polynomial bound for the renewal count.**
For `N` past the Theorem-F threshold with `log₂ log₂ N ≥ 40 · 2^33`, put `g := ⌊log₂ N / (200000 (log₂ log₂ N + 1)²)⌋`.
Then `2^g < 2^(36 + 12 log₂ log₂ N) · m3(N+2)`, i.e. `m3(N) ≥ N^{c/(log log N)²}`. No sieve theorem is cited: the sieve
input is `NT.brun_lower`. -/
theorem m3_quasipoly (N : ℕ) (hNF : 2 ^ (2 ^ 1626 + 400) ≤ N)
    (hlam0 : 40 * 2 ^ 33 ≤ Nat.log 2 (Nat.log 2 N)) :
    (2 : ℝ) ^ (Nat.log 2 N / (200000 * (Nat.log 2 (Nat.log 2 N) + 1) ^ 2)) <
      2 ^ (36 + 12 * Nat.log 2 (Nat.log 2 N)) * occ (N + 2) 3 := by
  classical
  have hN1 : 1 ≤ N := one_le_of_two_pow_le hNF
  have hmanyF := fun (T : ℕ) (h1 : 1 ≤ T) (h2 : T + 1 ≤ N)
    (hq : QT T (Kd N) < 2 ^ (Nat.log 2 N / 10)) => many_threes h1 h2 hNF hq
  clear hNF  -- keep the tower numeral away from `omega`
  set Ln := Nat.log 2 N with hLn
  set lam := Nat.log 2 Ln with hlam
  set LL := lam + 1
  set g := Ln / (200000 * LL ^ 2)
  set T := 2 ^ g
  -- basic facts
  have hLn0 : Ln ≠ 0 := by
    intro h; rw [h] at hlam; simp at hlam; omega
  have hLnlt : Ln < 2 ^ LL := Nat.lt_pow_succ_log_self (by norm_num) Ln
  have h2Ln : 2 ^ Ln ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlampow : 2 ^ lam ≤ Ln := Nat.pow_log_le_self 2 hLn0
  have hgL : g ≤ Ln := Nat.div_le_self _ _
  have hLLL : LL ≤ Ln := by
    have : lam + 1 ≤ 2 ^ lam := Nat.lt_two_pow_self
    omega
  have hg2 : 2 * g ≤ Ln := by
    have : 2 ≤ 200000 * LL ^ 2 := by have : 1 ≤ LL ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    calc 2 * g ≤ (200000 * LL ^ 2) * g := Nat.mul_le_mul_right _ this
      _ ≤ Ln := Nat.mul_div_le Ln _
  -- ℓ ≤ LL
  have hℓ : ellT T ≤ LL := by
    unfold ellT; rw [mT_pow]
    have : Nat.log 2 (g + 1) ≤ lam := Nat.log_mono_right (by omega)
    omega
  -- T + 1 ≤ N
  have hTN : T + 1 ≤ N := by
    have : 2 ^ g < 2 ^ Ln := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  -- the growth condition
  have hKd : Kd N = 8000 * lam := by
    simp only [Kd, jd]; rw [← hLn, ← hlam]; ring
  have hK : Kd N ≤ 8000 * LL := by rw [hKd]; omega
  have hk : Kd N ≤ 2 ^ (lam + 13) := by
    rw [hKd, pow_add]
    have : lam ≤ 2 ^ lam := Nat.lt_two_pow_self.le
    nlinarith
  have hQ := QT_le (T := T) (K := Kd N) (α := 26 + 12 * ellT T)
    (η := 24 + 12 * ellT T + (g + 2) * (84 + 48 * ellT T)) (τ := g) (k := lam + 13)
    (AT_le T) (H0T_le g) le_rfl hk
  have hE := E_bound (g := g) (LL := LL) (Ln := Ln) (ℓ := ellT T) (K := Kd N) (k := lam + 13)
    (by omega) hℓ hK (by omega) hgL hLLL hLnlt
  simp only at hE
  -- 10 (E + 1) ≤ Ln
  have hpoly : 2 ^ 30 * LL ^ 3 ≤ Ln := by
    have h1 := FactorCounting.poly_le_two_pow (D := 2 ^ 33) (ℓ := lam) (by
      have : max 128 (40 * 2 ^ 33) = 40 * 2 ^ 33 := by norm_num
      rw [this]; exact hlam0)
    have hLL2 : LL ≤ 2 * lam := by omega
    have h3 : LL ^ 3 ≤ (2 * lam) ^ 3 := Nat.pow_le_pow_left hLL2 3
    have h4 : lam ^ 3 ≤ lam ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have e : (2 * lam) ^ 3 = 8 * lam ^ 3 := by ring
    have e2 : (2 : ℕ) ^ 30 * 8 = 2 ^ 33 := by norm_num
    calc 2 ^ 30 * LL ^ 3 ≤ 2 ^ 30 * (8 * lam ^ 3) := by rw [← e]; exact Nat.mul_le_mul_left _ h3
      _ = 2 ^ 33 * lam ^ 3 := by rw [← e2]; ring
      _ ≤ 20 * 2 ^ 33 * lam ^ 4 := by nlinarith
      _ ≤ 2 ^ lam := h1
      _ ≤ Ln := hlampow
  have hgLL : 200000 * LL ^ 2 * g ≤ Ln := by
    have := Nat.mul_div_le Ln (200000 * LL ^ 2)
    simpa [g, mul_comm] using this
  set E := g + (Kd N + g + (24 + 12 * ellT T + (g + 2) * (84 + 48 * ellT T)) +
      Kd N * (26 + 12 * ellT T + (lam + 13)) + 4) + (24 + 12 * ellT T + (g + 2) * (84 + 48 * ellT T)) +
      (Kd N + g + (24 + 12 * ellT T + (g + 2) * (84 + 48 * ellT T)) +
        Kd N * (26 + 12 * ellT T + (lam + 13)) + 4) *
      (26 + 12 * ellT T + (Nat.log 2 (Kd N + g + (24 + 12 * ellT T + (g + 2) * (84 + 48 * ellT T)) +
        Kd N * (26 + 12 * ellT T + (lam + 13)) + 4) + 1)) + 2 with hEdef
  have h10 : 10 * (E + 1) ≤ Ln := by
    have : 10 * (9000 * LL ^ 2 * g) ≤ 9 * Ln / 20 * 1 + 0 := by
      have : 10 * (9000 * LL ^ 2 * g) * 20 ≤ 9 * Ln := by nlinarith
      omega
    have : 10 * (2 ^ 25 * LL ^ 3) + 10 ≤ Ln / 2 := by
      have hLL1 : 1 ≤ LL ^ 3 := Nat.one_le_pow _ _ (by omega)
      have : (2 : ℕ) ^ 30 = 32 * 2 ^ 25 := by norm_num
      omega
    omega
  have hQlt : QT T (Kd N) < 2 ^ (Ln / 10) := by
    refine lt_of_le_of_lt hQ (Nat.pow_lt_pow_right (by norm_num) ?_)
    omega
  have hmany := hmanyF T hT1 hTN hQlt
  -- #threes ≤ occ (N+2) 3, and B ≤ 2^(32+12λ)
  have hthree : (threesIn T (N + 1)).card ≤ occ (N + 2) 3 := by
    unfold threesIn occ
    apply card_le_card; intro j hj
    simp only [mem_filter, mem_Ioc, mem_range] at hj ⊢
    exact ⟨by omega, hj.2⟩
  have hB : 16 * BT T ≤ (2 : ℝ) ^ (36 + 12 * lam) := by
    have h1 := BT_le T
    have h2 : (2 : ℝ) ^ (20 + 12 * ellT T) ≤ 2 ^ (32 + 12 * lam) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc 16 * BT T ≤ 16 * (2 : ℝ) ^ (32 + 12 * lam) := by linarith
      _ = 2 ^ (36 + 12 * lam) := by
          rw [show 36 + 12 * lam = 4 + (32 + 12 * lam) by ring, pow_add (2 : ℝ) 4 (32 + 12 * lam)]; norm_num
  have hthreeR : ((threesIn T (N + 1)).card : ℝ) ≤ occ (N + 2) 3 := by exact_mod_cast hthree
  have hTR : (T : ℝ) = (2 : ℝ) ^ g := by simp [T]
  rw [hTR] at hmany
  calc (2 : ℝ) ^ g < 16 * BT T * (threesIn T (N + 1)).card := hmany
    _ ≤ 2 ^ (36 + 12 * lam) * occ (N + 2) 3 := by
        apply mul_le_mul hB hthreeR (by positivity) (by positivity)

end FactorCounting.QP
