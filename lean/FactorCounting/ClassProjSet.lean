import FactorCounting.ClassAllAppear

/-!
# S.1 for an arbitrary set of primes (notes/08b §2.5)

For a set `S` (of primes), `gSet S x = ∏_{p ∣ x, p ∈ S} p^{v_p(x)}` is the `S`-part of `x`.
* `isClassMap_gSet`: it is a class map.
* `projSet_all_appear`: if some prime `q ∉ S`, every positive integer occurs in proj_S.
  (For `S` = all primes, `gSet S = id` on positive integers and this is the main theorem.)
-/

namespace FactorCounting.Gen

open Classical in
/-- The `S`-part of `x`. -/
noncomputable def gSet (S : Set ℕ) (x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (· ∈ S), p ^ x.factorization p

lemma gSet_dvd (S : Set ℕ) (x : ℕ) : gSet S x ∣ x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  unfold gSet
  have h := Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k) (n := x)
  rw [Nat.prod_factorization_pow_eq_self hx] at h
  calc ∏ p ∈ x.primeFactors.filter (· ∈ S), p ^ x.factorization p
      ∣ ∏ p ∈ x.primeFactors, p ^ x.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = x := h.symm

lemma gSet_pos (S : Set ℕ) (x : ℕ) : 1 ≤ gSet S x := by
  classical
  unfold gSet
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)

lemma prime_dvd_gSet {S : Set ℕ} {x p : ℕ} (hp : p.Prime) (hd : p ∣ gSet S x) : p ∈ S := by
  classical
  unfold gSet at hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  have hq' := Finset.mem_filter.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hq'.1
  have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
  rw [this]; exact hq'.2

lemma gSet_of_primes_in {S : Set ℕ} {d : ℕ} (hd : d ≠ 0) (hS : ∀ p ∈ d.primeFactors, p ∈ S) :
    gSet S d = d := by
  classical
  unfold gSet
  rw [Finset.filter_true_of_mem hS]
  have h := Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k) (n := d)
  rw [Nat.prod_factorization_pow_eq_self hd] at h
  exact h.symm

lemma isClassMap_gSet (S : Set ℕ) : IsClassMap (gSet S) := by
  refine ⟨fun m _ => gSet_dvd S m, fun m _ => gSet_pos S m, fun m _ d hd => ?_⟩
  have hd0 : d ≠ 0 := by
    rintro rfl; have := gSet_pos S m; rw [zero_dvd_iff] at hd; omega
  apply gSet_of_primes_in hd0
  intro p hp
  exact prime_dvd_gSet (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans hd)

lemma gSet_prime_pow {S : Set ℕ} {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) (k : ℕ) :
    gSet S (q ^ k) = 1 := by
  classical
  unfold gSet
  apply Finset.prod_eq_one
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpq : p = q := by
    have := Nat.prime_of_mem_primeFactors hp'.1
    exact (Nat.prime_dvd_prime_iff_eq this hq).mp
      (this.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp'.1))
  exact absurd (hpq ▸ hp'.2) hqS

/-- **S.1.** If some prime is not in `S`, every positive integer occurs in proj_S. -/
theorem projSet_all_appear {S : Set ℕ} (hq : ∃ q, q.Prime ∧ q ∉ S) :
    ∀ k, 1 ≤ k → ∃ n, c (gSet S) n = k := by
  obtain ⟨q, hq, hqS⟩ := hq
  apply all_appear_of_classMap (isClassMap_gSet S).toDivMap
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have h1 := hB (show q ^ (B + 1) ∈ {x | gSet S x = 1} from gSet_prime_pow hq hqS (B + 1))
  have h2 : B + 1 < q ^ (B + 1) := Nat.lt_pow_self hq.one_lt
  omega

end FactorCounting.Gen
