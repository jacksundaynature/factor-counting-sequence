import FactorCounting.Dichotomy

/-!
# Structure under NOT-H2 (every value occurs only finitely often)

* `notH2_of_not_main`: if some positive integer is missing, every value occurs finitely often.
* `eventually_gt`: under NOT-H2, `F n → ∞`.
* `eventually_avoid`: the finitely many values taken up to time `T` eventually stop occurring.
* `omega_eventually_ge` (**height theorem, Ω form**): under NOT-H2, for every `K`, eventually
  every term has at least `K` prime factors counted with multiplicity. (Poverty-lemma induction.)
* `eventually_not_prime`: in particular, eventually no term is prime.
-/

namespace FactorCounting

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Every value occurs only finitely often. -/
def NotH2 : Prop := ∀ v : ℕ, ∃ N, ∀ n > N, F n ≠ v

lemma notH2_of_not_main (h : ¬ Main) : NotH2 := by
  intro v
  by_contra hv
  push Not at hv
  exact h (main_of_H2 ⟨v, hv⟩)

lemma notH2_iff_not_main : NotH2 ↔ ¬ Main := by
  refine ⟨fun h hm => ?_, notH2_of_not_main⟩
  obtain ⟨N, hN⟩ := h 3
  obtain ⟨n, hn, fn⟩ := threeRecurs_of_main hm N
  exact hN n hn fn

/-- Under NOT-H2, `F n → ∞`. -/
lemma eventually_gt (h : NotH2) (B : ℕ) : ∃ T, ∀ n ≥ T, B < F n := by
  obtain ⟨N, hN⟩ := cutoff (B + 1) (fun t _ ht => by
    obtain ⟨N, hN⟩ := h t
    obtain ⟨n, hn, fn⟩ := ht N
    exact hN n hn fn)
  exact ⟨N + 1, fun n hn => by have := hN n (by omega); omega⟩

/-- Under NOT-H2, the values taken at times `≤ T` all stop occurring after some time `N ≥ T`. -/
lemma eventually_avoid (h : NotH2) (T : ℕ) : ∃ N, T ≤ N ∧ ∀ n > N, ∀ j ≤ T, F n ≠ F j := by
  induction T with
  | zero =>
    obtain ⟨N, hN⟩ := h (F 0)
    refine ⟨N, Nat.zero_le _, fun n hn j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hN n hn
  | succ T ih =>
    obtain ⟨N1, hN1T, h1⟩ := ih
    obtain ⟨N2, h2⟩ := h (F (T + 1))
    refine ⟨max N1 (max N2 (T + 1)), by omega, fun n hn j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact h1 n (by omega) j (by omega)
    · exact h2 n (by omega)

/-- A proper divisor of a nonzero number has fewer prime factors. -/
lemma cardFactors_lt_of_dvd {d w : ℕ} (hw : w ≠ 0) (hd : d ∣ w) (hne : d ≠ w) : Ω d < Ω w := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hw
  have he0 : e ≠ 0 := by rintro rfl; simp at hw
  have he1 : e ≠ 1 := by rintro rfl; simp at hne
  rw [cardFactors_mul hd0 he0]
  have : 0 < Ω e := cardFactors_pos_iff_one_lt.mpr (by omega)
  omega

/-- **Height theorem (Ω form).** Under NOT-H2, for every `K` all sufficiently late terms have at
least `K` prime factors counted with multiplicity. -/
theorem omega_eventually_ge (h : NotH2) (K : ℕ) : ∃ T, ∀ n ≥ T, K ≤ Ω (F n) := by
  induction K with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T1, hT1⟩ := eventually_gt h (T + 3)
    obtain ⟨T2, hT2le, hT2⟩ := eventually_avoid h (max T T1 + 2)
    refine ⟨T2 + 1, fun n hn => ?_⟩
    by_contra hlt
    push Not at hlt
    have hK : Ω (F n) = K := le_antisymm (by omega) (hT n (by omega))
    classical
    have ex : ∃ t, F t = F n := ⟨n, rfl⟩
    set t := Nat.find ex with ht_def
    have ft : F t = F n := Nat.find_spec ex
    have ht : max T T1 + 2 < t := by
      by_contra hle
      exact hT2 n (by omega) t (by omega) ft.symm
    have hw0 : F n ≠ 0 := (F_pos n).ne'
    have hsub : (Finset.range (t + 1)).filter (fun j => F j ∣ F t) ⊆
        insert t (Finset.range (T + 2)) := by
      intro j hj
      rw [mem_D] at hj
      rw [Finset.mem_insert, Finset.mem_range]
      by_contra hcon
      push Not at hcon
      have hjt : j < t := by omega
      have hne : F j ≠ F n := Nat.find_min ex hjt
      have h1 := cardFactors_lt_of_dvd hw0 (ft ▸ hj.2) hne
      have h2 := hT j (by omega)
      omega
    have hle : F (t + 1) ≤ T + 3 := by
      rw [F_succ]
      unfold D
      refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
      simp
    have := hT1 (t + 1) (by omega)
    omega

/-- Under NOT-H2, eventually no term is prime. -/
theorem eventually_not_prime (h : NotH2) : ∃ T, ∀ n ≥ T, ¬ (F n).Prime := by
  obtain ⟨T, hT⟩ := omega_eventually_ge h 2
  refine ⟨T, fun n hn hp => ?_⟩
  have h2 := hT n hn
  rw [cardFactors_eq_one_iff_prime.mpr hp] at h2
  omega

end FactorCounting
