import FactorCounting.NT.BrunSieve

/-!
# The upper-bound sieve and the Euler-product bounds (notes/04 §32.5 (c))

Reusable form: `P = primesUpTo m` (primes `≤ z = 2^m`), any interval `(a, a+H]`.

* `smooth_recip_le`: for a finite set `S` of primes and any `X`,
  `Σ_{n ∈ [1,X], all prime factors in S} 1/n ≤ ∏_{p ∈ S} p/(p-1)` (induction on `S`).
* `log_le_prod`: `m log 2 ≤ log(2^m + 1) ≤ Σ_{n ≤ 2^m} 1/n ≤ ∏_{p ≤ 2^m} p/(p-1)`, hence
  `V_le`: `∏_{p ≤ 2^m} (1 - 1/p) ≤ 1/(m log 2)`.
* `pointwise_even`, `bonferroni_upper`: for even `r`, the truncated inclusion–exclusion over-counts the rough integers.
* `brun_upper`: for even `r`,
  `#{x ∈ (a, a+H] : no prime ≤ 2^m divides x} ≤ H (1/(m log 2) + (2/3)^{r+1} B) + (2^m + 1)^r`.
-/

namespace FactorCounting.NT

open Finset

/-- `n ≥ 1` with all prime factors in `S`, up to `X`. -/
def smoothIn (S : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ S)

lemma geom_le {q : ℕ} (hq : 2 ≤ q) (K : ℕ) :
    ∑ e ∈ range K, (1 / (q : ℝ)) ^ e ≤ (q : ℝ) / (q - 1) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hx : (1 / (q : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hx0 : (0 : ℝ) ≤ 1 / q := by positivity
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hx0 hx
  rw [← Finset.range_eq_Ico] at this
  refine this.trans (le_of_eq ?_)
  field_simp

/-- **Smooth reciprocal sums.** -/
theorem smooth_recip_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (X : ℕ) :
    ∑ n ∈ smoothIn S X, (1 : ℝ) / n ≤ ∏ p ∈ S, ((p : ℝ) / (p - 1)) := by
  classical
  induction S using Finset.induction_on generalizing X with
  | empty =>
    simp only [prod_empty]
    have : smoothIn ∅ X ⊆ {1} := by
      intro n hn
      simp only [smoothIn, mem_filter, mem_Icc, notMem_empty] at hn
      simp only [mem_singleton]
      by_contra h
      have hn1 : n ≠ 1 := h
      obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (show 1 < n by omega)
      exact hn.2 p hp
    calc ∑ n ∈ smoothIn ∅ X, (1 : ℝ) / n ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / n :=
          sum_le_sum_of_subset_of_nonneg this (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | insert q S hqS ih =>
    have hq : q.Prime := hS q (mem_insert_self _ _)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    -- n ↦ (v_q n, n / q^{v_q n})
    set T := (range (X + 1)) ×ˢ smoothIn S X
    have hmaps : ∀ n ∈ smoothIn (insert q S) X,
        (n.factorization q, n / q ^ n.factorization q) ∈ T := by
      intro n hn
      simp only [smoothIn, mem_filter, mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
      have hpos : 0 < n / q ^ n.factorization q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd)
        (pow_pos hq.pos _)
      simp only [T, mem_product, mem_range, smoothIn, mem_filter, mem_Icc]
      refine ⟨?_, ⟨hpos, (Nat.div_le_self _ _).trans hn.1.2⟩, ?_⟩
      · have : n.factorization q < n := Nat.factorization_lt q hn0
        omega
      · intro p hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpn : p ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Nat.div_dvd_of_dvd hdvd), hn0⟩
        rcases mem_insert.mp (hn.2 p hpn) with rfl | h
        · exfalso
          exact Nat.not_dvd_ordCompl hpp hn0 hpd
        · exact h
    have hinj : Set.InjOn (fun n => (n.factorization q, n / q ^ n.factorization q))
        (smoothIn (insert q S) X) := by
      intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      have ha0 : a ≠ 0 := by simp only [smoothIn, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha; omega
      have hb0 : b ≠ 0 := by simp only [smoothIn, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hb; omega
      rw [← Nat.ordProj_mul_ordCompl_eq_self a q, ← Nat.ordProj_mul_ordCompl_eq_self b q, hab.2, hab.1]
    have hval : ∀ n ∈ smoothIn (insert q S) X, (1 : ℝ) / n =
        (1 / (q : ℝ)) ^ (n.factorization q) * (1 / ((n / q ^ n.factorization q : ℕ) : ℝ)) := by
      intro n hn
      have hn0 : n ≠ 0 := by simp only [smoothIn, mem_filter, mem_Icc] at hn; omega
      have h := Nat.ordProj_mul_ordCompl_eq_self n q
      have hcast : (n : ℝ) = (q : ℝ) ^ n.factorization q * ((n / q ^ n.factorization q : ℕ) : ℝ) := by
        conv_lhs => rw [← h]
        push_cast; ring
      rw [hcast, one_div_pow, one_div_mul_one_div]
    calc ∑ n ∈ smoothIn (insert q S) X, (1 : ℝ) / n
        = ∑ n ∈ smoothIn (insert q S) X,
            (fun x : ℕ × ℕ => (1 / (q : ℝ)) ^ x.1 * (1 / ((x.2 : ℕ) : ℝ)))
              (n.factorization q, n / q ^ n.factorization q) := sum_congr rfl hval
      _ = ∑ x ∈ (smoothIn (insert q S) X).image
            (fun n => (n.factorization q, n / q ^ n.factorization q)),
            (1 / (q : ℝ)) ^ x.1 * (1 / ((x.2 : ℕ) : ℝ)) :=
          (sum_image (f := fun x : ℕ × ℕ => (1 / (q : ℝ)) ^ x.1 * (1 / ((x.2 : ℕ) : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ T, (1 / (q : ℝ)) ^ x.1 * (1 / ((x.2 : ℕ) : ℝ)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro x hx
            obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
            exact hmaps n hn
          · intro _ _ _; positivity
      _ = (∑ e ∈ range (X + 1), (1 / (q : ℝ)) ^ e) * ∑ n ∈ smoothIn S X, (1 : ℝ) / n := by
          rw [sum_product, sum_mul]
          apply sum_congr rfl; intro e _; rw [mul_sum]
      _ ≤ ((q : ℝ) / (q - 1)) * ∏ p ∈ S, ((p : ℝ) / (p - 1)) := by
          apply mul_le_mul (geom_le hq.two_le _) (ih hS' X) (by positivity)
          have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
          apply div_nonneg <;> linarith
      _ = ∏ p ∈ insert q S, ((p : ℝ) / (p - 1)) := by rw [prod_insert hqS]

/-- `m log 2 ≤ ∏_{p ≤ 2^m} p/(p-1)`. -/
theorem log_le_prod (m : ℕ) :
    (m : ℝ) * Real.log 2 ≤ ∏ p ∈ primesUpTo m, ((p : ℝ) / (p - 1)) := by
  classical
  have hsub : Icc 1 (2 ^ m) = smoothIn (primesUpTo m) (2 ^ m) := by
    ext n
    simp only [smoothIn, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2⟩, fun p hp => ?_⟩
      exact mem_primesUpTo.mpr ⟨(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans h2,
        Nat.prime_of_mem_primeFactors hp⟩
    · exact fun h => h.1
  have h1 := smooth_recip_le (primesUpTo m) (fun p hp => (mem_primesUpTo.mp hp).2) (2 ^ m)
  rw [← hsub] at h1
  have h2 : Real.log ((2 ^ m + 1 : ℕ) : ℝ) ≤ ∑ n ∈ (Icc (1 : ℕ) (2 ^ m)), (1 : ℝ) / (n : ℝ) := by
    have := log_add_one_le_harmonic (2 ^ m)
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have h3 : (m : ℝ) * Real.log 2 ≤ Real.log ((2 ^ m + 1 : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    push_cast; linarith
  linarith

/-- `∏_{p ≤ 2^m} (1 - 1/p) ≤ 1/(m log 2)`. -/
theorem V_le {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ primesUpTo m, (1 - 1 / (p : ℝ)) ≤ 1 / ((m : ℝ) * Real.log 2) := by
  have hpos : 0 < (m : ℝ) * Real.log 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hprod : (∏ p ∈ primesUpTo m, (1 - 1 / (p : ℝ))) * ∏ p ∈ primesUpTo m, ((p : ℝ) / (p - 1)) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one; intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesUpTo.mp hp).2.two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hV0 : 0 ≤ ∏ p ∈ primesUpTo m, (1 - 1 / (p : ℝ)) := by
    apply prod_nonneg; intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesUpTo.mp hp).2.two_le
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hL := log_le_prod m
  rw [le_div_iff₀ hpos]
  nlinarith

/-- Pointwise Bonferroni, even truncation. -/
lemma pointwise_even {m r : ℕ} (hr : Even r) (x : ℕ) :
    (if (∀ p ∈ primesUpTo m, ¬ p ∣ x) then 1 else 0 : ℤ) ≤
      ∑ S ∈ trunc m r, (if (∏ p ∈ S, p) ∣ x then (-1 : ℤ) ^ S.card else 0) := by
  classical
  set P := primesUpTo m
  set Q := P.filter (fun p => p ∣ x)
  have hdiv : ∀ S ∈ P.powerset, ((∏ p ∈ S, p) ∣ x ↔ S ⊆ Q) := by
    intro S hS
    rw [mem_powerset] at hS
    constructor
    · intro h p hp
      exact mem_filter.mpr ⟨hS hp, (dvd_prod_of_mem _ hp).trans h⟩
    · intro h
      apply Finset.prod_primes_dvd
      · intro p hp; exact (mem_primesUpTo.mp (hS hp)).2.prime
      · intro p hp; exact (mem_filter.mp (h hp)).2
  have hsum : ∑ S ∈ trunc m r, (if (∏ p ∈ S, p) ∣ x then (-1 : ℤ) ^ S.card else 0) =
      ∑ S ∈ Q.powerset, (if S.card ≤ r then (-1 : ℤ) ^ S.card else 0) := by
    rw [← sum_filter, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [trunc, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hSP, hr'⟩, hd⟩
      exact ⟨(hdiv S (mem_powerset.mpr hSP)).mp hd, hr'⟩
    · rintro ⟨hSQ, hr'⟩
      have hSP : S ⊆ P := hSQ.trans (filter_subset _ _)
      exact ⟨⟨hSP, hr'⟩, (hdiv S (mem_powerset.mpr hSP)).mpr hSQ⟩
  have hpc := sum_powerset_apply_card (fun k => if k ≤ r then (-1 : ℤ) ^ k else 0) (x := Q)
  rw [hsum, hpc]
  set w := Q.card
  by_cases hw : w = 0
  · have hQ : Q = ∅ := card_eq_zero.mp hw
    have hrough : ∀ p ∈ P, ¬ p ∣ x := by
      intro p hp hpx
      have : p ∈ Q := mem_filter.mpr ⟨hp, hpx⟩
      rw [hQ] at this; simp at this
    rw [if_pos hrough, hw]; simp
  · have hw1 : 1 ≤ w := by omega
    have hext : ∑ j ∈ range (w + 1), (w.choose j) • (if j ≤ r then (-1 : ℤ) ^ j else 0) =
        ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * (w.choose j : ℤ) := by
      have h1 : ∑ j ∈ range (w + 1), (w.choose j) • (if j ≤ r then (-1 : ℤ) ^ j else 0) =
          ∑ j ∈ range (w + r + 1), (w.choose j) • (if j ≤ r then (-1 : ℤ) ^ j else 0) := by
        apply sum_subset (range_subset_range.mpr (by omega))
        intro j _ hj
        rw [mem_range] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      have h2 : ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * (w.choose j : ℤ) =
          ∑ j ∈ range (w + r + 1), (w.choose j) • (if j ≤ r then (-1 : ℤ) ^ j else 0) := by
        apply sum_subset_zero_on_sdiff (range_subset_range.mpr (by omega))
        · intro j hj
          rw [mem_sdiff, mem_range, mem_range] at hj
          rw [if_neg (by omega)]; simp
        · intro j hj
          rw [mem_range] at hj
          rw [if_pos (by omega), nsmul_eq_mul]; ring
      rw [h1, h2]
    rw [hext, alt_choose w r hw1]
    obtain ⟨k, hk⟩ := hr
    have : (-1 : ℤ) ^ r = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
    rw [this]
    have h0 : (0 : ℤ) ≤ ((w - 1).choose r : ℤ) := by positivity
    split_ifs with h
    · exfalso
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < Q.card by omega)
      exact h p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    · linarith

/-- **Upper Bonferroni.** -/
theorem bonferroni_upper {m r : ℕ} (hr : Even r) (a H : ℕ) :
    ((roughSet m a H).card : ℤ) ≤
      ∑ S ∈ trunc m r, (-1 : ℤ) ^ S.card *
        (((Ioc a (a + H)).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℤ) := by
  classical
  have h1 : ∀ S ∈ trunc m r, (-1 : ℤ) ^ S.card *
      (((Ioc a (a + H)).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℤ) =
      ∑ x ∈ Ioc a (a + H), (if (∏ p ∈ S, p) ∣ x then (-1 : ℤ) ^ S.card else 0) := by
    intro S _
    rw [card_filter]; push_cast
    rw [mul_sum]
    apply sum_congr rfl; intro x _
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ((roughSet m a H).card : ℤ) =
      ∑ x ∈ Ioc a (a + H), (if (∀ p ∈ primesUpTo m, ¬ p ∣ x) then (1 : ℤ) else 0) := by
    unfold roughSet; rw [card_filter]; push_cast; rfl
  rw [h2]
  exact sum_le_sum fun x _ => pointwise_even hr x

/-- **Elementary upper-bound sieve.** -/
theorem brun_upper {m r : ℕ} (hm : 1 ≤ m) (hr : Even r) (a H : ℕ) :
    ((roughSet m a H).card : ℝ) ≤
      H * (1 / ((m : ℝ) * Real.log 2) + (2 / 3) ^ (r + 1) * Bm m) + ((2 : ℝ) ^ m + 1) ^ r := by
  classical
  set P := primesUpTo m
  have hbon := bonferroni_upper (m := m) hr a H
  have hbonR : ((roughSet m a H).card : ℝ) ≤ ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card *
      (((Ioc a (a + H)).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℝ) := by
    exact_mod_cast hbon
  have hterm : ∀ S ∈ trunc m r,
      (-1 : ℝ) ^ S.card * (((Ioc a (a + H)).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℝ) ≤
      (-1 : ℝ) ^ S.card * (H / ∏ p ∈ S, (p : ℝ)) + 1 := by
    intro S hS
    have hSP : S ⊆ P := mem_powerset.mp (mem_filter.mp hS).1
    have hd : 1 ≤ ∏ p ∈ S, p := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p hp =>
      (mem_primesUpTo.mp (hSP hp)).2.ne_zero)
    have hc := mult_count a H (∏ p ∈ S, p) hd
    push_cast at hc
    rw [abs_le] at hc
    rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h] <;> linarith [hc.1, hc.2]
  have hsum1 := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum1
  have hHsum : ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card * (H / ∏ p ∈ S, (p : ℝ)) =
      H * ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) := by
    rw [mul_sum]; apply sum_congr rfl; intro S _; ring
  rw [hHsum] at hsum1
  -- Σ_trunc ≤ V + tail
  have hsplit := sum_filter_add_sum_filter_not P.powerset (fun S => S.card ≤ r)
    (fun S => (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ))
  rw [← prod_one_sub_eq] at hsplit
  have htail_abs : -(∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ r), 1 / ∏ p ∈ S, (p : ℝ)) ≤
      ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ r), (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) := by
    rw [← sum_neg_distrib]
    apply sum_le_sum; intro S hS
    have := prod_pos_P S (mem_powerset.mp (mem_filter.mp hS).1)
    rw [neg_div', div_le_div_iff_of_pos_right this]
    rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h] <;> norm_num
  have htl := tail_le hm r
  have hV := V_le hm
  have hmain : ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) ≤
      1 / ((m : ℝ) * Real.log 2) + (2 / 3) ^ (r + 1) * Bm m := by
    have : ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) =
        ∑ S ∈ P.powerset.filter (fun S => S.card ≤ r), (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) := rfl
    linarith
  have hcard := trunc_card m r
  have hPc : ((P.card : ℝ) + 1) ^ r ≤ ((2 : ℝ) ^ m + 1) ^ r := by
    apply pow_le_pow_left₀ (by positivity)
    have : (P.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast primesUpTo_card m
    linarith
  have hH0 : (0 : ℝ) ≤ H := by positivity
  have := mul_le_mul_of_nonneg_left hmain hH0
  linarith

end FactorCounting.NT
