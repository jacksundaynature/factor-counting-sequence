import FactorCounting.Counter
import FactorCounting.Runs

/-!
# The density bound C8 and prime towers C9 (an internal report 3.4(iv)-(v)), under NOT-H2

* `coprime_count_blocks`: `#{x ∈ [k, k + P q) : P ⊥ x} = φ(P) q`.
* `values_not_coprime` (NOT-H2): there is `P ≥ 2` such that no value `≥ 2` is coprime to `P`.
* `density_bound` (**C8**): with this `P`, for all `N ≥ 1` and `v ≥ 2`,
  `φ(P) (occ N v + E N v) ≤ P · E N v + P · φ(P)`,
  i.e. `occ N v ≤ (P/φ(P) − 1) · E N v + P` (finite-time form of `m(v) ≤ (1/δ − 1) P(v) + O(1)`).
* `tower_bound` (**C9**): for every prime power, `φ(P)^a · occ N (p^a) ≤ a · P^a · φ(P)`,
  i.e. `occ N (p^a) ≤ a φ(P) (P/φ(P))^a`.
-/

namespace FactorCounting

lemma coprime_count_blocks (P k q : ℕ) :
    ((Finset.Ico k (k + P * q)).filter (fun x => P.Coprime x)).card = P.totient * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k + P * (q + 1) = (k + P * q) + P by ring]
    rw [← Finset.Ico_union_Ico_eq_Ico (by omega : k ≤ k + P * q) (by omega : k + P * q ≤ k + P * q + P),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, Nat.filter_coprime_Ico_eq_totient]
    ring

theorem values_not_coprime (h : NotH2) :
    ∃ P, 2 ≤ P ∧ ∀ n, 2 ≤ F n → ¬ P.Coprime (F n) := by
  obtain ⟨B, hB⟩ := small_divisor h
  refine ⟨(B + 2).factorial, ?_, fun n hn hcop => ?_⟩
  · have := Nat.self_le_factorial (B + 2); omega
  obtain ⟨e, he2, heB, hed⟩ := hB (F n) ⟨n, rfl⟩ hn
  have h1 : e ∣ (B + 2).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hc : e.Coprime e := (hcop.coprime_dvd_left h1).coprime_dvd_right hed
  rw [Nat.coprime_self] at hc
  omega

open Classical in
/-- **C8 (finite-time form).** -/
theorem density_bound (h : NotH2) : ∃ P, 2 ≤ P ∧ ∀ N v, 1 ≤ N → 2 ≤ v →
    P.totient * (occ N v + E N v) ≤ P * E N v + P * P.totient := by
  obtain ⟨P, hP2, hP⟩ := values_not_coprime h
  refine ⟨P, hP2, fun N v hN hv => ?_⟩
  set A := occ N v + E N v
  have hD : D N v = 2 + A := by have := D_eq_two_add_occ_add_E hN hv; omega
  set q := A / P
  have hPq : P * q ≤ A := Nat.mul_div_le A P
  -- the coprime integers in [3, 3 + P q) are non-values in (2, D N v]
  have hsub : (Finset.Ico 3 (3 + P * q)).filter (fun x => P.Coprime x) ⊆
      (Finset.Ioc 2 (D N v)).filter (fun y => ∀ n, F n ≠ y) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, fun n hn => ?_⟩
    exact hP n (by omega) (hn ▸ hx.2)
  have h1 := Finset.card_le_card hsub
  rw [coprime_count_blocks] at h1
  have h2 := nonvalue_count_le (v := v) hN
  -- φ q ≤ E, and A < P (q + 1)
  have h3 : P.totient * q ≤ E N v := h1.trans h2
  have h4 : A < P * (q + 1) := Nat.lt_mul_div_succ A (show 0 < P by omega)
  have hφP : P.totient ≤ P := Nat.totient_le P
  calc P.totient * A ≤ P.totient * (P * (q + 1)) := Nat.mul_le_mul_left _ h4.le
    _ = P * (P.totient * q) + P * P.totient := by ring
    _ ≤ P * E N v + P * P.totient := by gcongr

lemma E_prime_pow_le {N p a : ℕ} (hp : p.Prime) (hN : 1 ≤ N) :
    E N (p ^ (a + 1)) + 2 ≤ D N (p ^ a) := by
  have hsplit := D_split (p ^ a) hN
  rw [D_one] at hsplit
  unfold E
  have : ((Finset.range (N + 1)).filter
      (fun j => F j ∣ p ^ (a + 1) ∧ F j ≠ p ^ (a + 1) ∧ F j ≠ 1)) ⊆
      (Finset.Ico (1 + 1) (N + 1)).filter (fun j => F j ∣ p ^ a) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
    obtain ⟨hjN, hdvd, hne, h1⟩ := hj
    refine ⟨⟨?_, hjN⟩, ?_⟩
    · by_contra hj; interval_cases j
      · exact h1 F_zero
      · exact h1 F_one
    · obtain ⟨c, hc, hcF⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hca : c ≠ a + 1 := fun h => hne (by rw [hcF, h])
      rw [hcF]; exact Nat.pow_dvd_pow p (by omega)
  have := Finset.card_le_card this
  omega

lemma D_one_eq {N : ℕ} (hN : 1 ≤ N) : D N 1 = 2 := by
  have h := D_split 1 hN
  rw [D_one] at h
  have : (Finset.Ico (1 + 1) (N + 1)).filter (fun j => F j ∣ 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j hj hd
    rw [Finset.mem_Ico] at hj
    have := two_le_F (n := j) (by omega)
    have := Nat.le_of_dvd one_pos hd
    omega
  rw [this] at h; simpa using h

/-- **C9 (prime towers).** `T_a = D N (p^a) − 2` satisfies `φ(P)^a T_a ≤ a P^a φ(P)`; for `a ≥ 1`,
`occ N (p^a) ≤ T_a`. -/
theorem tower_bound (h : NotH2) : ∃ P, 2 ≤ P ∧ ∀ N p a, 1 ≤ N → p.Prime → 1 ≤ a →
    P.totient ^ a * occ N (p ^ a) ≤ a * P ^ a * P.totient := by
  obtain ⟨P, hP2, hP⟩ := density_bound h
  refine ⟨P, hP2, fun N p a hN hp ha => ?_⟩
  set φ := P.totient
  have hφP : φ ≤ P := Nat.totient_le P
  have key : ∀ a, φ ^ a * (D N (p ^ a) - 2) ≤ a * P ^ a * φ := by
    intro a
    induction a with
    | zero => simp only [pow_zero]; rw [D_one_eq hN]; simp
    | succ a ih =>
      have hv : 2 ≤ p ^ (a + 1) := by
        calc 2 ≤ p := hp.two_le
          _ ≤ p ^ (a + 1) := Nat.le_self_pow (by omega) p
      have hDa := D_eq_two_add_occ_add_E hN hv
      have hC8 := hP N (p ^ (a + 1)) hN hv
      have hE := E_prime_pow_le (N := N) (a := a) hp hN
      set T := D N (p ^ a) - 2
      have hET : E N (p ^ (a + 1)) ≤ T := by omega
      have hT1 : D N (p ^ (a + 1)) - 2 = occ N (p ^ (a + 1)) + E N (p ^ (a + 1)) := by omega
      rw [hT1]
      have step1 : φ * (occ N (p ^ (a + 1)) + E N (p ^ (a + 1))) ≤ P * T + P * φ :=
        hC8.trans (by gcongr)
      have hpow : φ ^ a ≤ P ^ a := Nat.pow_le_pow_left hφP a
      calc φ ^ (a + 1) * (occ N (p ^ (a + 1)) + E N (p ^ (a + 1)))
          = φ ^ a * (φ * (occ N (p ^ (a + 1)) + E N (p ^ (a + 1)))) := by ring
        _ ≤ φ ^ a * (P * T + P * φ) := Nat.mul_le_mul_left _ step1
        _ = P * (φ ^ a * T) + P * (φ ^ a * φ) := by ring
        _ ≤ P * (a * P ^ a * φ) + P * (P ^ a * φ) := by gcongr
        _ = (a + 1) * P ^ (a + 1) * φ := by ring
  have hv : 2 ≤ p ^ a := by
    calc 2 ≤ p := hp.two_le
      _ ≤ p ^ a := Nat.le_self_pow (by omega) p
  have hDa := D_eq_two_add_occ_add_E hN hv
  have hk := key a
  have : occ N (p ^ a) ≤ D N (p ^ a) - 2 := by omega
  exact (Nat.mul_le_mul_left _ this).trans hk

end FactorCounting
