import FactorCounting.Basic
import FactorCounting.WindowCounter

/-!
# Localised confinement: the elementary (sieve-free) core of notes/04 §31 / paper §12

Everything here is unconditional and elementary; the sieve input of §12.2 (the Fundamental Lemma,
Halberstam–Richert Thm 2.5) is NOT formalised and stays a cited hypothesis.

Map to `notes/08_paper.md` §12:
* (1) `minimal_divisor` — the minimal-divisor lemma used in the proof of Theorem 12.1
  (notes/04 §31.1, step "the minimal seen divisor's first occurrence is followed by 3").
* (2) `localised_divisor`, `localised_prime`, `localised_not_coprime` — Theorem 12.1 (H(i)):
  if no `3` occurs at times in `(T, N+1]`, every term at a time in `(T, N]` has a divisor in
  `[2, T]`, hence a prime factor `≤ T`, hence is not coprime to `lcm(2, …, T)`.
* (3) `localised_count` — the counting form behind Theorem 12.3 (H″): if `r` threes occur at times
  in `(T, N+1]`, there is a set `W` of at most `r` integers `> T`, all `T`-rough, such that every
  term at a time in `(T, N]` has a prime factor `≤ T` or is divisible by some `w ∈ W`.
* (4) `localised_window`, `localised_window'` — the finite statement into which the sieve lower
  bound of Theorem 12.2 (H′) is plugged: with no `3` in `(T, N+2]` (resp. `(T, N+1]`), for every
  `v ≥ 2` the number of `T`-rough integers in the counter range `(D T v, D N v]` is at most
  `winP T N v` (resp. `winP T N v + 1`).
-/

namespace FactorCounting

/-! ## (1) The minimal-divisor lemma -/

/-- For `F t ≥ 2` there is a divisor `w ≥ 2` of `F t` which is a value seen by time `t`, whose first
occurrence `s ≤ t` is preceded by no occurrence of a proper divisor `> 1` of `w`; consequently
`F (s+1) = 3`. (`w` is a smallest value `≥ 2` dividing `F t` among `F 0, …, F t`.) -/
theorem minimal_divisor {t : ℕ} (h2 : 2 ≤ F t) :
    ∃ w s, w ∣ F t ∧ 2 ≤ w ∧ s ≤ t ∧ F s = w ∧ (∀ j < s, F j ≠ w) ∧
      (∀ j ≤ s, F j ∣ w → F j = 1 ∨ F j = w) ∧ F (s + 1) = 3 := by
  classical
  have hP : ∃ w, ∃ j ≤ t, F j = w ∧ w ∣ F t ∧ 2 ≤ w := ⟨F t, t, le_rfl, rfl, dvd_rfl, h2⟩
  set w := Nat.find hP with hwdef
  obtain ⟨j0, hj0, hFj0, hwt, hw2⟩ := Nat.find_spec hP
  have hmin : ∀ u < w, ¬ ∃ j ≤ t, F j = u ∧ u ∣ F t ∧ 2 ≤ u := fun u hu => Nat.find_min hP hu
  have hQ : ∃ s, F s = w := ⟨j0, hFj0⟩
  set s := Nat.find hQ with hsdef
  have hFs : F s = w := Nat.find_spec hQ
  have hs0 : s ≤ j0 := Nat.find_min' hQ hFj0
  have hfirst : ∀ j < s, F j ≠ w := fun j hj => Nat.find_min hQ hj
  have hprim : ∀ j ≤ s, F j ∣ w → F j = 1 ∨ F j = w := by
    intro j hj hd
    by_cases h1 : F j = 1
    · exact Or.inl h1
    right
    have hpos := F_pos j
    have hle : F j ≤ w := Nat.le_of_dvd (by omega) hd
    by_contra hne
    exact hmin (F j) (lt_of_le_of_ne hle hne) ⟨j, by omega, rfl, hd.trans hwt, by omega⟩
  have hs2 : 2 ≤ s := by
    by_contra h
    rcases (show s = 0 ∨ s = 1 by omega) with h' | h'
    · rw [h', F_zero] at hFs; omega
    · rw [h', F_one] at hFs; omega
  refine ⟨w, s, hwt, hw2, by omega, hFs, hfirst, hprim, ?_⟩
  refine first_primitive_three hs2 hFs fun j hj hd => ?_
  rcases hprim j hj.le hd with h | h
  · exact h
  · exact absurd h (hfirst j hj)

/-! ## (2) Theorem H(i) (paper Theorem 12.1) -/

/-- `T`-rough: every prime factor exceeds `T` (as a decidable bounded statement). -/
def Rough (T y : ℕ) : Prop := ∀ p ∈ y.primeFactors, T < p

instance (T : ℕ) : DecidablePred (Rough T) := fun y => by unfold Rough; infer_instance

lemma rough_iff {T y : ℕ} (hy : y ≠ 0) : Rough T y ↔ ∀ p, p.Prime → p ∣ y → T < p := by
  unfold Rough
  simp only [Nat.mem_primeFactors]
  exact ⟨fun h p hp hd => h p ⟨hp, hd, hy⟩, fun h p ⟨hp, hd, _⟩ => h p hp hd⟩

/-- **Theorem H(i)**, divisor form: if no `3` occurs at times in `(T, N+1]`, every term at a time
in `(T, N]` has a divisor `w` with `2 ≤ w ≤ T`. -/
theorem localised_divisor {T N t : ℕ} (hT : 1 ≤ T)
    (hno : ∀ j, T < j → j ≤ N + 1 → F j ≠ 3) (hTt : T < t) (htN : t ≤ N) :
    ∃ w, w ∣ F t ∧ 2 ≤ w ∧ w ≤ T := by
  obtain ⟨w, s, hwt, hw2, hst, hFs, -, -, h3⟩ := minimal_divisor (two_le_F (n := t) (by omega))
  have hsT : s + 1 ≤ T := by
    by_contra h
    exact hno (s + 1) (by omega) (by omega) h3
  exact ⟨w, hwt, hw2, by have := F_le s; omega⟩

/-- **Theorem H(i)**, prime form: such a term has a prime factor `≤ T`. -/
theorem localised_prime {T N t : ℕ} (hT : 1 ≤ T)
    (hno : ∀ j, T < j → j ≤ N + 1 → F j ≠ 3) (hTt : T < t) (htN : t ≤ N) :
    ∃ p, p.Prime ∧ p ∣ F t ∧ p ≤ T := by
  obtain ⟨w, hwt, hw2, hwT⟩ := localised_divisor hT hno hTt htN
  exact ⟨w.minFac, Nat.minFac_prime (by omega), (Nat.minFac_dvd w).trans hwt,
    (Nat.minFac_le (by omega)).trans hwT⟩

/-- `lcm(2, …, T)`. -/
def lcmUpTo (T : ℕ) : ℕ := (Finset.Icc 2 T).lcm id

/-- **Theorem H(i)**, coprimality form: such a term is not coprime to `lcm(2, …, T)`. -/
theorem localised_not_coprime {T N t : ℕ} (hT : 1 ≤ T)
    (hno : ∀ j, T < j → j ≤ N + 1 → F j ≠ 3) (hTt : T < t) (htN : t ≤ N) :
    ¬ Nat.Coprime (F t) (lcmUpTo T) := by
  obtain ⟨w, hwt, hw2, hwT⟩ := localised_divisor hT hno hTt htN
  intro hc
  have hwl : w ∣ lcmUpTo T :=
    Finset.dvd_lcm (s := Finset.Icc 2 T) (f := id) (Finset.mem_Icc.mpr ⟨hw2, hwT⟩)
  have h1 : w ∣ 1 := hc ▸ Nat.dvd_gcd hwt hwl
  have := Nat.le_of_dvd one_pos h1
  omega

/-! ## (3) The counting form behind H″ (paper Theorem 12.3) -/

/-- The threes at times in `(T, N+1]`. -/
def threesIn (T N : ℕ) : Finset ℕ := (Finset.Ioc T (N + 1)).filter (fun j => F j = 3)

lemma exists_small_prime_of_not_rough {T w : ℕ} (hw : w ≠ 0) (h : ¬ Rough T w) :
    ∃ p, p.Prime ∧ p ∣ w ∧ p ≤ T := by
  rw [rough_iff hw] at h
  simp only [not_forall, not_lt] at h
  obtain ⟨p, hp, hd, hle⟩ := h
  exact ⟨p, hp, hd, hle⟩

lemma lt_of_rough {T w : ℕ} (hw : 2 ≤ w) (h : Rough T w) : T < w := by
  have hp := Nat.minFac_prime (show w ≠ 1 by omega)
  have := (rough_iff (by omega)).mp h _ hp (Nat.minFac_dvd w)
  exact lt_of_lt_of_le this (Nat.minFac_le (by omega))

/-- **Counting form.** If `r = #threesIn T N` threes occur at times in `(T, N+1]`, there is a set
`W` of at most `r` integers, each `> T` and `T`-rough, such that every term at a time in `(T, N]`
has a prime factor `≤ T` or is divisible by some `w ∈ W`. (`W` consists of the predecessors of
those threes that are `T`-rough; `r = 0` recovers Theorem H(i) in prime form.) -/
theorem localised_count {T N : ℕ} (hT : 1 ≤ T) :
    ∃ W : Finset ℕ, W.card ≤ (threesIn T N).card ∧ (∀ w ∈ W, T < w ∧ Rough T w) ∧
      ∀ t, T < t → t ≤ N → (∃ p, p.Prime ∧ p ∣ F t ∧ p ≤ T) ∨ ∃ w ∈ W, w ∣ F t := by
  classical
  refine ⟨((threesIn T N).image (fun j => F (j - 1))).filter (fun w => 2 ≤ w ∧ Rough T w),
    (Finset.card_filter_le _ _).trans Finset.card_image_le, ?_, ?_⟩
  · intro w hw
    obtain ⟨-, hw2, hr⟩ := Finset.mem_filter.mp hw
    exact ⟨lt_of_rough hw2 hr, hr⟩
  · intro t hTt htN
    obtain ⟨w, s, hwt, hw2, hst, hFs, -, -, h3⟩ := minimal_divisor (two_le_F (n := t) (by omega))
    by_cases hsT : s + 1 ≤ T
    · left
      have hwT : w ≤ T := by have := F_le s; omega
      exact ⟨w.minFac, Nat.minFac_prime (by omega), (Nat.minFac_dvd w).trans hwt,
        (Nat.minFac_le (by omega)).trans hwT⟩
    by_cases hr : Rough T w
    · right
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s + 1, ?_, ?_⟩, hw2, hr⟩, hwt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, h3⟩
      · simpa using hFs
    · left
      obtain ⟨p, hp, hd, hle⟩ := exists_small_prime_of_not_rough (by omega) hr
      exact ⟨p, hp, hd.trans hwt, hle⟩

/-! ## (4) The window form (the finite statement into which the sieve bound of §12.2 is plugged) -/

/-- **Window form.** If no `3` occurs at times in `(T, N+2]`, then for every `v ≥ 2` the number of
`T`-rough integers in the counter range `(D T v, D N v]` is at most `winP T N v`. -/
theorem localised_window {T N v : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) (hv : 2 ≤ v)
    (hno : ∀ j, T < j → j ≤ N + 2 → F j ≠ 3) :
    ((Finset.Ioc (D T v) (D N v)).filter (Rough T)).card ≤ winP T N v := by
  have hX : winX (Rough T) T N v = 0 := by
    unfold winX
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro t ht ⟨-, hr⟩
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
    obtain ⟨p, hp, hd, hle⟩ := localised_prime (N := N + 1) (t := t + 1) hT
      (fun j h1 h2 => hno j h1 (by omega)) (by omega) (by omega)
    have := (rough_iff (F_pos _).ne').mp hr p hp hd
    omega
  have := window_hits (Rough T) hT hTN hv
  omega

/-- **Window form, `(T, N+1]` version.** If no `3` occurs at times in `(T, N+1]`, the bound holds up
to one exceptional visit (the visit at time `N`, whose successor is not covered). -/
theorem localised_window' {T N v : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) (hv : 2 ≤ v)
    (hno : ∀ j, T < j → j ≤ N + 1 → F j ≠ 3) :
    ((Finset.Ioc (D T v) (D N v)).filter (Rough T)).card ≤ winP T N v + 1 := by
  have hX : winX (Rough T) T N v ≤ 1 := by
    unfold winX
    refine (Finset.card_le_card (t := {N}) ?_).trans (by simp)
    intro t ht
    obtain ⟨ht', -, hr⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht'
    rw [Finset.mem_singleton]
    by_contra hne
    obtain ⟨p, hp, hd, hle⟩ := localised_prime (t := t + 1) hT hno (by omega) (by omega)
    have := (rough_iff (F_pos _).ne').mp hr p hp hd
    omega
  have := window_hits (Rough T) hT hTN hv
  omega

end FactorCounting
