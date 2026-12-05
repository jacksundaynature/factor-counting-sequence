import FactorCounting.Localised
import FactorCounting.EffWindow
import FactorCounting.FinalL
import FactorCounting.NT.Growth
import FactorCounting.DensityThree

/-!
# Effective recurrence of 3 and effective first occurrences (tower version; no sieve)

Formalises notes/04 §31.1-31.3 (Theorem H with the modulus `(T+1)!` in place of `lcm(2..T)`, and
Corollaries 31.2/31.3), i.e. paper §12.1 together with the tower-type bound of Remark 11.1.

* `noOneMod_of_no_three`: no `3` in `(T, N+1]` ⇒ `NoOneMod T N (T+1)!` (via `localised_divisor`).
* `count_of_no_three`: no `3` in `(T, M+3]` ⇒ `#{n ∈ (0,M] : Ω(F n) < k} ≤ Bd ((T+1)! + T) k`.
* `growth_explicit`: for `N ≥ Φ T` (explicit), `Bd ((T+1)! + T) (Kd N) < 2^(log₂ N / 10)`.
* `theoremF_explicit`: Theorem F (`FinalL.theoremF_L`) with the explicit threshold `NF = 2^(2^1626+400)`
  (`NT.Sizes.sizes_explicit`, `NT.DensityWindow.windowDensity_at`).
* `next_three_explicit`: for every `T ≥ 1` some `j ∈ (T, max NF (PhiT T) + 3]` has `F j = 3`.
* `first_occurrence_explicit`: every `k ≥ 1` occurs by time `(Gstep NF)^[k] 3 + 1`,
  `Gstep NF T = max NF (PhiT T) + T + 3`.
* `next_three`, `first_occurrence_bound`: the same with the threshold of `theoremF_L` (kept for reference).

Everything is explicit: `NF = 2^(2^1626 + 400)` and
  `PhiT T = 2 ^ 2 ^ max 128 (40 · D)`,  `D = P J (P J 8000)`,  `P J x = x (x + J + 2) + 2`,  `J = (T+1)! + T`.
No sieve is used. (The bare statement "∃ Φ, ∀ T, ∃ j ∈ (T, Φ T], F j = 3" would carry no information
beyond `MainTheorem.main`; the content here is the explicit `Φ`.)
-/

namespace FactorCounting

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-! ## From "no 3" to the window hypothesis -/

theorem noOneMod_of_no_three {T N : ℕ} (hT : 1 ≤ T)
    (hno : ∀ j, T < j → j ≤ N + 1 → F j ≠ 3) : NoOneMod T N (T + 1).factorial := by
  intro n hTn hnN _ hmod
  obtain ⟨e, hed, he2, heT⟩ := localised_divisor hT hno hTn hnN
  have h1 : e ∣ (T + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have h2 : e ∣ F n % (T + 1).factorial := (Nat.dvd_mod_iff h1).mpr hed
  rw [hmod] at h2
  have := Nat.le_of_dvd one_pos h2
  omega

theorem count_of_no_three {T M : ℕ} (hT : 1 ≤ T) (hno : ∀ j, T < j → j ≤ M + 3 → F j ≠ 3) (k : ℕ) :
    ((Finset.Ioc 0 M).filter (fun n => Ω (F n) < k)).card ≤ Bd ((T + 1).factorial + T) k := by
  have hP2 : 2 ≤ (T + 1).factorial := by
    have := Nat.self_le_factorial (T + 1); omega
  exact count_lowOmega_win hP2 (noOneMod_of_no_three hT hno) k

/-! ## Explicit growth -/

/-- `16 m^4 ≤ 2^m` for `m ≥ 64`. -/
lemma sixteen_pow_four_le (m : ℕ) (hm : 64 ≤ m) : 16 * m ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
      have h1 : 64 * m ^ 3 ≤ m ^ 4 := by
        rw [pow_succ m 3]; rw [mul_comm]; exact Nat.mul_le_mul_left _ hm
      have h2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : m ≤ m ^ 2 := by nlinarith
      have h4 : 1 ≤ m := by omega
      have e : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
      omega
    rw [pow_succ 2 m]; omega

/-- `20 D ℓ^4 ≤ 2^ℓ` once `ℓ ≥ max 128 (40 D)`. -/
lemma poly_le_two_pow {D ℓ : ℕ} (hℓ : max 128 (40 * D) ≤ ℓ) : 20 * D * ℓ ^ 4 ≤ 2 ^ ℓ := by
  have h128 : 128 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hD : 40 * D ≤ ℓ := le_trans (le_max_right _ _) hℓ
  set a := ℓ / 2
  set m := ℓ - a
  have hm : 64 ≤ m := by omega
  have hlm : ℓ ≤ 2 * m := by omega
  have h1 : 16 * m ^ 4 ≤ 2 ^ m := sixteen_pow_four_le m hm
  have h2 : ℓ ^ 4 ≤ 16 * m ^ 4 := by
    calc ℓ ^ 4 ≤ (2 * m) ^ 4 := Nat.pow_le_pow_left hlm 4
      _ = 16 * m ^ 4 := by ring
  have h3 : 20 * D ≤ 2 ^ a := by
    have : 20 * D ≤ a := by omega
    exact le_trans this (Nat.lt_two_pow_self).le
  calc 20 * D * ℓ ^ 4 ≤ 2 ^ a * 2 ^ m := Nat.mul_le_mul h3 (h2.trans h1)
    _ = 2 ^ ℓ := by rw [← pow_add]; congr 1; omega

/-- The constant `D J = P J (P J 8000)` of the exponent bound. -/
def Dexp (J : ℕ) : ℕ := NT.Growth.P J (NT.Growth.P J 8000)

/-- The explicit threshold `Φ T`. -/
def PhiT (T : ℕ) : ℕ := 2 ^ 2 ^ max 128 (40 * Dexp ((T + 1).factorial + T))

lemma growth_explicit (J N : ℕ) (hN : 2 ^ 2 ^ max 128 (40 * Dexp J) ≤ N) :
    Bd J (NT.Kd N) < 2 ^ (Nat.log 2 N / 10) := by
  set ℓ0 := max 128 (40 * Dexp J)
  set L := Nat.log 2 N
  set ℓ := Nat.log 2 L
  have hL : 2 ^ ℓ0 ≤ L := Nat.le_log_of_pow_le (by norm_num) hN
  have hℓ : ℓ0 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hL
  have hL0 : L ≠ 0 := by have := Nat.one_le_two_pow (n := ℓ0); omega
  have h2ℓ : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 hL0
  have hℓ1 : 1 ≤ ℓ := by have : 128 ≤ ℓ0 := le_max_left _ _; omega
  have hk : NT.Kd N = 8000 * ℓ := by unfold NT.Kd NT.jd; ring
  have ha : NT.Growth.P J (8000 * ℓ) ≤ NT.Growth.P J 8000 * ℓ ^ 2 := NT.Growth.P_mul_le J 8000 ℓ hℓ1
  have hb : NT.Growth.P J (NT.Growth.P J (8000 * ℓ)) ≤ Dexp J * ℓ ^ 4 := by
    calc NT.Growth.P J (NT.Growth.P J (8000 * ℓ)) ≤ NT.Growth.P J (NT.Growth.P J 8000 * ℓ ^ 2) :=
          NT.Growth.P_mono J ha
      _ ≤ Dexp J * (ℓ ^ 2) ^ 2 := NT.Growth.P_mul_le J _ (ℓ ^ 2) (Nat.one_le_pow _ _ hℓ1)
      _ = Dexp J * ℓ ^ 4 := by ring
  have hpoly := poly_le_two_pow (D := Dexp J) hℓ
  have hD : 1 ≤ Dexp J := by unfold Dexp NT.Growth.P; omega
  have hl4 : 1 ≤ ℓ ^ 4 := Nat.one_le_pow _ _ hℓ1
  have hexp : NT.Growth.P J (NT.Growth.P J (8000 * ℓ)) < L / 10 := by
    have : 10 * (Dexp J * ℓ ^ 4 + 1) ≤ L := by
      have : 10 ≤ 10 * (Dexp J * ℓ ^ 4) := by nlinarith
      have e : 20 * Dexp J * ℓ ^ 4 = 2 * (10 * (Dexp J * ℓ ^ 4)) := by ring
      omega
    omega
  have hgBd : Bd J (NT.Kd N) = NT.Growth.gBd J (NT.Kd N) := rfl
  rw [hgBd, hk]
  calc NT.Growth.gBd J (8000 * ℓ) ≤ 2 ^ NT.Growth.P J (NT.Growth.P J (8000 * ℓ)) :=
        NT.Growth.gBd_le J _
    _ < 2 ^ (L / 10) := Nat.pow_lt_pow_right (by norm_num) hexp

/-! ## Effective recurrence of 3 -/

/-- The explicit threshold of Theorem F (`NT.Sizes.sizes_explicit`; `2^4000` for the density). -/
-- `NF = 2^(2^1626 + 400)` is notation, and the numeral is never compared with a differently-shaped
-- term: a `def` (or a closed side goal) makes the kernel try to evaluate it.
local notation "NF" => (2 ^ (2 ^ 1626 + 400) : ℕ)

lemma le_of_tower {x N : ℕ} (hx : 12 ≤ x) (hN : 2 ^ (2 ^ x + 400) ≤ N) : 2 ^ 4000 ≤ N := by
  have h2 : 2 ^ 12 ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have h3 : 2 ^ 4000 ≤ 2 ^ (2 ^ x + 400) := Nat.pow_le_pow_right (by norm_num) (by
    have : (4096 : ℕ) = 2 ^ 12 := by norm_num
    omega)
  exact h3.trans hN

/-- **Theorem F with an explicit threshold**: for `N ≥ NF`, at least `2^(log₂ N / 10)` indices
`n ∈ (0, N]` have `Ω(F n) < Kd N`. (Same proof as `FinalL.theoremF_L`, with `NT.windowDensity_at`
and `NT.Sizes.sizes_explicit` in place of the existential thresholds.) -/
theorem theoremF_explicit (N : ℕ) (hN : NF ≤ N) :
    2 ^ (Nat.log 2 N / 10) ≤ ((Finset.Ioc 0 N).filter (fun n => Ω (F n) < NT.Kd N)).card := by
  have hdens := (NT.windowDensity_at N (le_of_tower (x := 1626) (by norm_num) hN)).1
  obtain ⟨⟨hT1, hTN, hV, hD, hVN, hDN⟩, hbig, ⟨hη0, hη, hκ⟩, hτ, h45⟩ :=
    NT.Sizes.sizes_explicit N hN
  clear hN  -- keep the tower numeral away from `omega`
  by_contra hlt
  push Not at hlt
  set T := NT.Sizes.Tp N
  set X := ((Finset.Ico (T + 1) (N + 1)).filter (fun n => Ω (F n) < NT.Kd N)).card
  have hXle : X ≤ ((Finset.Ioc 0 N).filter (fun n => Ω (F n) < NT.Kd N)).card := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have hXb : X < NT.Sizes.bp N := lt_of_le_of_lt hXle hlt
  obtain ⟨hH4, hH5⟩ := h45 X hXb
  have hτ' : ∀ n ≤ N, (F n).divisors.card ≤ NT.Sizes.τp N := fun n hn =>
    hτ (F n) (F_pos n) (le_trans (F_le n) (by omega))
  exact theoremF_core (N := N) (T := T) (K := NT.Kd N) (E := NT.Ed N) (V := NT.Sizes.Vp N)
    (Hh := NT.Sizes.Hp N) (D := NT.Sizes.Dp N) (τm := NT.Sizes.τp N) (η := NT.Sizes.ηp N)
    hT1 hTN hdens hη0 hη hκ hτ' hV hD hbig hVN hDN hH4 hH5

/-- Effective recurrence of `3` from any Theorem-F threshold `N₀`. -/
theorem next_three_of {N₀ : ℕ}
    (hF : ∀ N ≥ N₀, 2 ^ (Nat.log 2 N / 10) ≤ ((Finset.Ioc 0 N).filter (fun n => Ω (F n) < NT.Kd N)).card) :
    ∀ T, 1 ≤ T → ∃ j, T < j ∧ j ≤ max N₀ (PhiT T) + 3 ∧ F j = 3 := by
  intro T hT
  set N := max N₀ (PhiT T)
  by_contra hcon
  push Not at hcon
  have hno : ∀ j, T < j → j ≤ N + 3 → F j ≠ 3 := fun j h1 h2 => hcon j h1 h2
  have hcount := count_of_no_three hT hno (NT.Kd N)
  have hb := hF N (le_max_left _ _)
  have hg := growth_explicit ((T + 1).factorial + T) N (le_max_right _ _)
  omega

/-- **Effective Theorem H (tower version), fully explicit.** For every `T ≥ 1` a `3` occurs at some
time in `(T, max NF (PhiT T) + 3]`. -/
theorem next_three_explicit : ∀ T, 1 ≤ T → ∃ j, T < j ∧ j ≤ max NF (PhiT T) + 3 ∧ F j = 3 :=
  next_three_of theoremF_explicit

/-- The same with the (non-computed) threshold of `FinalL.theoremF_L`. -/
theorem next_three : ∃ N₀ : ℕ, ∀ T, 1 ≤ T → ∃ j, T < j ∧ j ≤ max N₀ (PhiT T) + 3 ∧ F j = 3 := by
  obtain ⟨N₀, hF⟩ := theoremF_L
  exact ⟨N₀, next_three_of hF⟩

/-! ## Effective first occurrences (Corollary 31.3) -/

lemma P_mono_J {J J' x : ℕ} (h : J ≤ J') : NT.Growth.P J x ≤ NT.Growth.P J' x := by
  unfold NT.Growth.P
  have : x * (x + J + 2) ≤ x * (x + J' + 2) := Nat.mul_le_mul_left _ (by omega)
  omega

lemma PhiT_mono {T T' : ℕ} (h : T ≤ T') : PhiT T ≤ PhiT T' := by
  unfold PhiT Dexp
  have hJ : (T + 1).factorial + T ≤ (T' + 1).factorial + T' :=
    Nat.add_le_add (Nat.factorial_le (by omega)) h
  have h1 : NT.Growth.P ((T + 1).factorial + T) 8000 ≤ NT.Growth.P ((T' + 1).factorial + T') 8000 :=
    P_mono_J hJ
  have h2 : NT.Growth.P ((T + 1).factorial + T) (NT.Growth.P ((T + 1).factorial + T) 8000) ≤
      NT.Growth.P ((T' + 1).factorial + T') (NT.Growth.P ((T' + 1).factorial + T') 8000) :=
    (NT.Growth.P_mono _ h1).trans (P_mono_J hJ)
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  exact max_le_max le_rfl (Nat.mul_le_mul_left _ h2)

/-- The step function of the iteration. -/
def Gstep (N₀ T : ℕ) : ℕ := max N₀ (PhiT T) + T + 3

lemma Gstep_mono (N₀ : ℕ) {T T' : ℕ} (h : T ≤ T') : Gstep N₀ T ≤ Gstep N₀ T' := by
  unfold Gstep
  have := max_le_max (le_refl N₀) (PhiT_mono h)
  omega

lemma iter_mono (N₀ : ℕ) : ∀ m {x y : ℕ}, x ≤ y → (Gstep N₀)^[m] x ≤ (Gstep N₀)^[m] y
  | 0, _, _, h => h
  | m + 1, _, _, h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact iter_mono N₀ m (Gstep_mono N₀ h)

lemma iter_le_succ (N₀ : ℕ) (m x : ℕ) : (Gstep N₀)^[m] x ≤ (Gstep N₀)^[m + 1] x := by
  rw [Function.iterate_succ_apply]
  exact iter_mono N₀ m (by unfold Gstep; omega)

lemma iter_le_add (N₀ : ℕ) (m x : ℕ) : ∀ a, (Gstep N₀)^[m] x ≤ (Gstep N₀)^[m + a] x
  | 0 => le_rfl
  | a + 1 => (iter_le_add N₀ m x a).trans (iter_le_succ N₀ (m + a) x)

lemma occ_three_three : occ 3 3 = 1 := by decide

/-- The `m`-th occurrence of `3` happens by time `Gstep^[m-1] 3`. -/
theorem mth_three {N₀ : ℕ}
    (hN : ∀ T, 1 ≤ T → ∃ j, T < j ∧ j ≤ max N₀ (PhiT T) + 3 ∧ F j = 3) :
    ∀ m, ∃ t, t ≤ (Gstep N₀)^[m] 3 ∧ F t = 3 ∧ occ t 3 = m + 1 := by
  intro m
  induction m with
  | zero => exact ⟨3, le_rfl, F_three, occ_three_three⟩
  | succ m ih =>
    classical
    obtain ⟨t, ht, hFt, hocc⟩ := ih
    have ht3 : 3 ≤ t := F_eq_three_ge hFt
    have hex : ∃ j, t < j ∧ F j = 3 := by
      obtain ⟨j, h1, _, h3⟩ := hN t (by omega)
      exact ⟨j, h1, h3⟩
    set j := Nat.find hex
    obtain ⟨hj1, hj3⟩ := Nat.find_spec hex
    have hjmin : ∀ i, t < i → i < j → F i ≠ 3 := fun i h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
    have hjle : j ≤ max N₀ (PhiT t) + 3 := by
      obtain ⟨j', h1, h2, h3⟩ := hN t (by omega)
      exact (Nat.find_min' hex ⟨h1, h3⟩).trans h2
    refine ⟨j, ?_, hj3, ?_⟩
    · rw [Function.iterate_succ_apply']
      calc j ≤ Gstep N₀ t := by unfold Gstep; omega
        _ ≤ Gstep N₀ ((Gstep N₀)^[m] 3) := Gstep_mono N₀ ht
    · rw [occ_split 3 hj1.le, hocc]
      have : (Finset.Ico (t + 1) (j + 1)).filter (fun i => F i = 3) = {j} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_contra hne
          exact hjmin i (by omega) (by omega) h3
        · rintro rfl; exact ⟨⟨by omega, by omega⟩, hj3⟩
      rw [this]; simp

/-- **Effective first occurrences.** With the absolute constant `N₀` of `next_three`, every `k ≥ 1`
occurs at some time `n ≤ (Gstep N₀)^[k] 3 + 1`. -/
theorem first_occurrence_of {N₀ : ℕ}
    (hN : ∀ T, 1 ≤ T → ∃ j, T < j ∧ j ≤ max N₀ (PhiT T) + 3 ∧ F j = 3) :
    ∀ k, 1 ≤ k → ∃ n, n ≤ (Gstep N₀)^[k] 3 + 1 ∧ F n = k := by
  intro k hk
  have h3 : 3 ≤ (Gstep N₀)^[k] 3 := by
    have := iter_le_add N₀ 0 3 k; simpa using this
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · exact ⟨0, by omega, F_zero⟩
  · exact ⟨2, by omega, F_two⟩
  · obtain ⟨t, ht, hFt, hocc⟩ := mth_three hN (k - 3)
    refine ⟨t + 1, ?_, ?_⟩
    · have := iter_le_add N₀ (k - 3) 3 3
      rw [show k - 3 + 3 = k by omega] at this
      omega
    · rw [succ_three hFt, hocc]; omega

/-- **Effective first occurrences, fully explicit**: every `k ≥ 1` occurs by time
`(Gstep NF)^[k] 3 + 1`, where `Gstep NF T = max NF (PhiT T) + T + 3`. -/
theorem first_occurrence_explicit : ∀ k, 1 ≤ k → ∃ n, n ≤ (Gstep NF)^[k] 3 + 1 ∧ F n = k :=
  first_occurrence_of next_three_explicit

theorem first_occurrence_bound :
    ∃ N₀ : ℕ, ∀ k, 1 ≤ k → ∃ n, n ≤ (Gstep N₀)^[k] 3 + 1 ∧ F n = k := by
  obtain ⟨N₀, hN⟩ := next_three
  exact ⟨N₀, first_occurrence_of hN⟩

end FactorCounting
