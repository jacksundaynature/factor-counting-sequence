import FactorCounting.ClassFinal

/-!
# Corollaries of Theorem S (notes/08b_scope.md §2): the radical world and every `proj_S` world

* `rad m = ∏_{p ∣ m} p`; `isClassMap_rad`: it is a class map (its classes are the squarefree numbers).
* `rad_class_recurs`: in the rad-world `c rad` (`c (n+1) = #{j ≤ n : rad (c j) ∣ rad (c n)}`) some radical
  class is visited infinitely often.
* `projS_class_recurs`: the same for every `S`-part map `gS S`, `S` a finite set of primes (from `theoremS`;
  `ProjSMain.projS_some_class_recurs` is an independent proof).
-/

namespace FactorCounting.Gen

/-- The radical. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

lemma rad_dvd (m : ℕ) : rad m ∣ m := Nat.prod_primeFactors_dvd m

lemma rad_pos (m : ℕ) : 1 ≤ rad m :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)

lemma squarefree_rad (m : ℕ) : Squarefree (rad m) := by
  unfold rad
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    exact (Nat.coprime_iff_isRelPrime).mp ((Nat.coprime_primes hp' hq').mpr hpq)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree

lemma isClassMap_rad : IsClassMap rad := by
  refine ⟨fun m _ => rad_dvd m, fun m _ => rad_pos m, fun m _ d hd => ?_⟩
  exact Nat.prod_primeFactors_of_squarefree ((squarefree_rad m).squarefree_of_dvd hd)

/-- **Radical world.** Some radical class recurs. -/
theorem rad_class_recurs : ∃ s, ∀ N, ∃ n > N, rad (c rad n) = s :=
  theoremS rad isClassMap_rad

/-- **`proj_S` worlds** (from Theorem S). -/
theorem projS_class_recurs {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∃ s, ∀ N, ∃ n > N, gS S (c (gS S) n) = s :=
  theoremS (gS S) (isClassMap_gS hS)

end FactorCounting.Gen
