import FactorCounting.Conditional

/-!
# F is not eventually nondecreasing (an internal report 2.6, notes/03 Prop 3.2)

* `repeat_then_succ`: `F n = F (n+1) → F (n+2) = F (n+1) + 1`.
* `not_eventually_monotone`: there is no `T` with `F n ≤ F (n+1)` for all `n ≥ T`.
-/

namespace FactorCounting

lemma repeat_then_succ {n : ℕ} (h : F n = F (n + 1)) : F (n + 2) = F (n + 1) + 1 := by
  have e1 : F (n + 2) = D (n + 1) (F (n + 1)) := F_succ (n + 1)
  have e2 := D_succ n (F (n + 1))
  rw [if_pos dvd_rfl] at e2
  have e3 : D n (F (n + 1)) = F (n + 1) := by rw [← h, ← F_succ n]; exact h.symm
  omega

theorem not_eventually_monotone : ¬ ∃ T, ∀ n ≥ T, F n ≤ F (n + 1) := by
  rintro ⟨T, hT⟩
  -- monotone on intervals
  have hmono : ∀ a b, T ≤ a → a ≤ b → F a ≤ F b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih => exact ih.trans (hT b (by omega))
  -- each value occurs at most twice after T
  have hthree : ∀ j₁ j₂ j₃, T ≤ j₁ → j₁ < j₂ → j₂ < j₃ → F j₁ = F j₃ → False := by
    intro j₁ j₂ j₃ h1 h12 h23 heq
    have e1 : F j₁ = F (j₁ + 1) :=
      le_antisymm (hT j₁ h1) (heq ▸ hmono (j₁ + 1) j₃ (by omega) (by omega))
    have e2 : F (j₁ + 2) = F (j₁ + 1) + 1 := repeat_then_succ e1
    have := hmono (j₁ + 2) j₃ (by omega) (by omega)
    omega
  have hfiber : ∀ (n v : ℕ), ((Finset.Ico (T + 1) (n + 1)).filter (fun j => F j = v)).card ≤ 2 := by
    intro n v
    by_contra hc
    push Not at hc
    set s := (Finset.Ico (T + 1) (n + 1)).filter (fun j => F j = v)
    -- three distinct elements
    obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.mp hc
    simp only [s, Finset.mem_filter, Finset.mem_Ico] at ha hb hc'
    rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy b c with h2 | h2 | h2 <;>
      rcases lt_trichotomy a c with h3 | h3 | h3 <;>
      first
        | omega
        | exact hthree a b c (by omega) h1 h2 (ha.2.trans hc'.2.symm)
        | exact hthree a c b (by omega) h3 (by omega) (ha.2.trans hb.2.symm)
        | exact hthree b a c (by omega) (by omega) h3 (hb.2.trans hc'.2.symm)
        | exact hthree b c a (by omega) h2 (by omega) (hb.2.trans ha.2.symm)
        | exact hthree c a b (by omega) (by omega) h1 (hc'.2.trans hb.2.symm)
        | exact hthree c b a (by omega) (by omega) (by omega) (hc'.2.trans ha.2.symm)
  -- upper bound: F (n+1) ≤ T + 1 + 4 √(F n)
  have hupper : ∀ n, T ≤ n → F (n + 1) ≤ T + 1 + 2 * (2 * Nat.sqrt (F n)) := by
    intro n hn
    rw [F_succ, D_split (F n) hn]
    have h1 := D_le T (F n)
    have h2 : ((Finset.Ico (T + 1) (n + 1)).filter (fun j => F j ∣ F n)).card ≤
        2 * (F n).divisors.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := (F n).divisors)]
      · calc ∑ d ∈ (F n).divisors, (((Finset.Ico (T + 1) (n + 1)).filter (fun j => F j ∣ F n)).filter
              (fun j => F j = d)).card
            ≤ ∑ _d ∈ (F n).divisors, 2 := by
              apply Finset.sum_le_sum; intro d _
              refine le_trans (Finset.card_le_card ?_) (hfiber n d)
              intro j hj; simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1.1, hj.2⟩
          _ = 2 * (F n).divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · intro j hj
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
        simp only [Finset.mem_coe, Nat.mem_divisors]
        exact ⟨hj.2, (F_pos n).ne'⟩
    have h3 := card_divisors_le_two_sqrt (F n)
    omega
  -- lower bound: F (T + 2k) ≥ k
  have hlower : ∀ k, k ≤ F (T + 2 * k) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hstep : F (T + 2 * k) + 1 ≤ F (T + 2 * k + 2) := by
        by_cases he : F (T + 2 * k) = F (T + 2 * k + 1)
        · have := repeat_then_succ he; omega
        · have h1 := hT (T + 2 * k) (by omega)
          have h2 : F (T + 2 * k + 1) ≤ F (T + 2 * k + 2) := hT (T + 2 * k + 1) (by omega)
          omega
      rw [show T + 2 * (k + 1) = T + 2 * k + 2 by ring]; omega
  -- contradiction at k = 100 (T+1)^2
  have hsq1 : T + 1 ≤ (T + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  set k := 100 * (T + 1) ^ 2 with hk
  have hk1 : 1 ≤ k := by omega
  have hlow := hlower k
  have hup := hupper (T + 2 * k - 1) (by omega)
  rw [show T + 2 * k - 1 + 1 = T + 2 * k by omega] at hup
  have hFle : F (T + 2 * k - 1) ≤ 4 * k := by
    have := F_le (T + 2 * k - 1)
    have : T ≤ k := by omega
    omega
  have hsq : Nat.sqrt (F (T + 2 * k - 1)) ≤ 20 * (T + 1) := by
    calc Nat.sqrt (F (T + 2 * k - 1)) ≤ Nat.sqrt ((20 * (T + 1)) ^ 2) :=
          Nat.sqrt_le_sqrt (by rw [show (20 * (T + 1)) ^ 2 = 4 * k by ring]; exact hFle)
      _ = 20 * (T + 1) := by rw [sq]; exact Nat.sqrt_eq _
  have : k ≤ T + 1 + 80 * (T + 1) := by omega
  omega

end FactorCounting
