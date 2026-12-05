import FactorCounting.ClassFinal
import FactorCounting.ProjSRenewal
import FactorCounting.ClassCor

/-!
# Corollaries of Theorem S (notes/08b §1.2, §2.5)

* `cofinite_of_recurs` (Lemma 1.2): if some class recurs, every integer from some point on occurs.
* `cofinite_of_classMap`: hence, for every class map, every integer from some point on occurs.
* `all_appear_of_classMap`: if infinitely many integers have class 1, then every positive integer
  occurs (renewal through class 1, Lemma 1.1(e)).
* `projS_all_appear_S`: S.1 for every finite set `S` of primes (second proof, via Theorem S).
* `rad_all_appear` (S.2): every positive integer occurs in the radical-inclusion world
  `c (n+1) = #{j ≤ n : rad (c j) ∣ rad (c n)}` (`rad` from ClassCor.lean, by notes/04).
-/

namespace FactorCounting.Gen

variable {g : ℕ → ℕ}

/-- **Lemma 1.2.** If some class recurs, every integer from some point on occurs. -/
theorem cofinite_of_recurs (hg : DivMap g) (hrec : ∃ s, ∀ N, ∃ n > N, g (c g n) = s) :
    ∃ K0, ∀ y ≥ K0, ∃ n, c g n = y := by
  classical
  set s := Nat.find hrec
  have hs : ∀ N, ∃ n > N, g (c g n) = s := Nat.find_spec hrec
  have hdiv : ∀ d ∈ s.divisors.filter (· < s), ∃ N, ∀ n > N, g (c g n) ≠ d := by
    intro d hd
    have hlt : d < s := (Finset.mem_filter.mp hd).2
    have := Nat.find_min hrec hlt
    push Not at this
    exact this
  obtain ⟨T0, hT0⟩ := eventually_avoid_set _ hdiv
  obtain ⟨i, hi, fi⟩ := hs T0
  have hspos : 0 < s := by rw [← fi]; exact cl_pos hg i
  have stable : ∀ n > i, g (c g n) ∣ s → g (c g n) = s := by
    intro n hn hd
    by_contra hne
    have hle : g (c g n) ≤ s := Nat.le_of_dvd hspos hd
    exact hT0 n (by omega) (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd, hspos.ne'⟩, lt_of_le_of_ne hle hne⟩)
  refine ⟨Dg g i s, fun y hy => ?_⟩
  obtain ⟨n, _, fn, sn⟩ := class_returns fi hs stable (y - Dg g i s)
  exact ⟨n + 1, by rw [c_succ, fn, sn]; omega⟩

/-- **Theorem S, cofinite form.** -/
theorem cofinite_of_classMap (hg : DivMap g) : ∃ K0, ∀ y ≥ K0, ∃ n, c g n = y :=
  cofinite_of_recurs hg (theoremS1 g hg)

/-- **Every positive integer occurs** in the g-world when class 1 is infinite. -/
theorem all_appear_of_classMap (hg : DivMap g) (hinf : Set.Infinite {x | g x = 1}) :
    ∀ k, 1 ≤ k → ∃ n, c g n = k := by
  obtain ⟨K0, hK0⟩ := cofinite_of_classMap hg
  apply all_appear_of_class_one_recurs hg.one
  intro N
  obtain ⟨x, hx, hxN⟩ := hinf.exists_gt (N + 1 + K0)
  obtain ⟨n, hn⟩ := hK0 x (by omega)
  have := c_le (g := g) n
  exact ⟨n, by omega, by rw [hn]; exact hx⟩

/-- **S.1 for finite `S`** (second proof, via Theorem S). -/
theorem projS_all_appear_S {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ k, 1 ≤ k → ∃ n, c (gS S) n = k :=
  all_appear_of_classMap (isClassMap_gS hS).toDivMap (classOne_infinite hS)

/-! ### S.2: the radical world -/

lemma rad_one' : rad 1 = 1 := by simp [rad]
lemma rad_prime' {p : ℕ} (hp : p.Prime) : rad p = p := by simp [rad, hp.primeFactors]

lemma Dg_zero' (g : ℕ → ℕ) (x : ℕ) : Dg g 0 x = if g (c g 0) ∣ x then 1 else 0 := by
  unfold Dg; rw [Finset.range_one, Finset.filter_singleton]; split_ifs <;> simp

lemma cr1 : c rad 1 = 1 := by
  rw [c_succ, Dg_zero', c_zero, rad_one']; simp
lemma cr2 : c rad 2 = 2 := by
  rw [c_succ, Dg_succ, Dg_zero', cr1, c_zero, rad_one']; simp
lemma cr3 : c rad 3 = 3 := by
  rw [c_succ, Dg_succ, Dg_succ, Dg_zero', cr2, cr1, c_zero, rad_one', rad_prime' Nat.prime_two]; simp
lemma D33 : Dg rad 3 3 = 3 := by
  rw [Dg_succ, Dg_succ, Dg_succ, Dg_zero', cr3, cr2, cr1, c_zero, rad_one', rad_prime' Nat.prime_two,
    rad_prime' Nat.prime_three]; norm_num

lemma rad_ge_two {m : ℕ} (hm : 2 ≤ m) : 2 ≤ rad m := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hmem : m.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
  have hd : m.minFac ∣ rad m := Finset.dvd_prod_of_mem _ hmem
  exact le_trans hp.two_le (Nat.le_of_dvd (rad_pos m) hd)

lemma cr_ge_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ c rad n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [c_succ]; unfold Dg
  have hsub : ({0, 1} : Finset ℕ) ⊆ (Finset.range (m + 1)).filter (fun j => rad (c rad j) ∣ rad (c rad m)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hj with rfl | rfl
    · exact ⟨by omega, by rw [c_zero, rad_one']; exact one_dvd _⟩
    · exact ⟨by omega, by rw [cr1, rad_one']; exact one_dvd _⟩
  exact (Finset.card_le_card hsub).trans' (by simp)

lemma cocc_rad_one {t : ℕ} (ht : 1 ≤ t) : cocc rad t 1 = 2 := by
  unfold cocc
  rw [show (Finset.range (t + 1)).filter (fun j => rad (c rad j) = 1) = {0, 1} by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      by_contra hj
      have := rad_ge_two (cr_ge_two (n := j) (by omega)); omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, by rw [c_zero, rad_one']⟩
      · exact ⟨by omega, by rw [cr1, rad_one']⟩]
  simp

/-- In the radical world, 3 recurs. -/
lemma rad_three_recurs : ∀ N, ∃ n > N, rad (c rad n) = 3 := by
  classical
  obtain ⟨K0, hK0⟩ := cofinite_of_classMap isClassMap_rad.toDivMap
  intro N
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (K0 + N + 3)
  obtain ⟨t', ht'⟩ := hK0 p (by omega)
  have ex : ∃ t, rad (c rad t) = p := ⟨t', by rw [ht', rad_prime' hpr]⟩
  set t := Nat.find ex
  have ht : rad (c rad t) = p := Nat.find_spec ex
  have hfirst : ∀ j < t, rad (c rad j) ≠ p := fun j hj => Nat.find_min ex hj
  have hct : p ≤ c rad t := ht ▸ cl_le isClassMap_rad.toDivMap (c_pos t)
  have htle := c_le (g := rad) t
  have hcocc : cocc rad t p = 1 := by
    unfold cocc
    rw [Finset.card_eq_one]
    refine ⟨t, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, h⟩
      by_contra hne; exact hfirst j (by omega) h
    · rintro rfl; exact ⟨by omega, ht⟩
  have hsucc : c rad (t + 1) = 3 := by
    rw [c_succ, ht, Dg_eq_sum t hpr.ne_zero, Nat.Prime.divisors hpr,
      Finset.sum_pair (Ne.symm hpr.one_lt.ne'), cocc_rad_one (by omega), hcocc]
  refine ⟨t + 1, by omega, ?_⟩
  rw [hsucc, rad_prime' Nat.prime_three]

/-- **S.2.** Every positive integer occurs in the radical-inclusion world. -/
theorem rad_all_appear : ∀ k, 1 ≤ k → ∃ n, c rad n = k := by
  intro k hk
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | h3
  · exact ⟨0, c_zero⟩
  · exact ⟨2, cr2⟩
  · have fi : rad (c rad 3) = 3 := by rw [cr3, rad_prime' Nat.prime_three]
    have stable : ∀ n > 3, rad (c rad n) ∣ 3 → rad (c rad n) = 3 := by
      intro n hn hd
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
      · have := rad_ge_two (cr_ge_two (n := n) (by omega)); omega
      · exact h
    obtain ⟨n, _, fn, sn⟩ := class_returns fi rad_three_recurs stable (k - 3)
    exact ⟨n + 1, by rw [c_succ, fn, sn, D33]; omega⟩

end FactorCounting.Gen
