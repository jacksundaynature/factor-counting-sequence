import FactorCounting.GenCounter

/-!
# The projected sequences proj_S

For a finite set `S` of primes, `gS S x = ∏_{p ∈ S} p ^ v_p(x)` is the `S`-smooth part of `x`, and
proj_S is the class-map sequence `c (gS S)`:
`c 0 = 1`, `c (n+1) = #{ j ≤ n : gS(c j) ∣ gS(c n) }`.

* `gS_one`, `gS_eq_one_of_coprime` (`x` coprime to `R = ∏ S` has class 1), `classOne_infinite`.
* **Claim (i)** `projS_succ_of_classOne`: the `k`-th term coprime to `S` is followed by `k`.
* `projS_all_iff`: every positive integer occurs in proj_S iff infinitely many terms have class 1
  (are coprime to every prime of `S`).
* `projS_density` (C8 for proj_S): if only finitely many terms have class 1, then with
  `R = ∏ S` there is `Y ≥ 1` such that for all `n` and all classes `s`
  `φ(R) (cocc n s + Eg n s) ≤ R · Eg n s + R φ(R) + φ(R) Y`,
  i.e. class multiplicities satisfy `m(s) ≤ κ · (smaller-class events) + O(1)` with
  `κ = R/φ(R) − 1 = 1/δ(S) − 1`, `δ(S) = ∏_{p ∈ S} (1 − 1/p)`.
-/

namespace FactorCounting.Gen

/-- `S`-smooth part. -/
def gS (S : Finset ℕ) (x : ℕ) : ℕ := ∏ p ∈ S, p ^ x.factorization p

lemma gS_one (S : Finset ℕ) : gS S 1 = 1 := by simp [gS]

lemma gS_eq_one_of_coprime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℕ}
    (hx : (∏ p ∈ S, p).Coprime x) : gS S x = 1 := by
  unfold gS
  apply Finset.prod_eq_one
  intro p hp
  have hpd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hp
  have hnd : ¬ p ∣ x := by
    intro hpx
    have hc : p.Coprime p := (hx.coprime_dvd_left hpd).coprime_dvd_right hpx
    rw [Nat.coprime_self] at hc
    exact (hS p hp).one_lt.ne' hc
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]

lemma classOne_infinite {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Set.Infinite {x | gS S x = 1} := by
  set R := ∏ p ∈ S, p
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hcop : R.Coprime (R * (B + 1) + 1) :=
    (Nat.coprime_mul_left_add_right R 1 (B + 1)).mpr (Nat.coprime_one_right R)
  have := hB (show R * (B + 1) + 1 ∈ {x | gS S x = 1} from gS_eq_one_of_coprime hS hcop)
  have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero)
  nlinarith

/-- **Claim (i).** -/
theorem projS_succ_of_classOne (S : Finset ℕ) {n : ℕ} (h : gS S (c (gS S) n) = 1) :
    c (gS S) (n + 1) = cocc (gS S) n 1 :=
  succ_of_class_one h

/-- Every positive integer occurs in proj_S iff infinitely many terms are coprime to `S`. -/
theorem projS_all_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∀ k, 1 ≤ k → ∃ n, c (gS S) n = k) ↔ ∀ N, ∃ n > N, gS S (c (gS S) n) = 1 :=
  ⟨class_one_recurs_of_all_appear (classOne_infinite hS),
   all_appear_of_class_one_recurs (gS_one S)⟩

open Classical in
/-- **Density bound (C8) for proj_S.** -/
theorem projS_density {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hfin : ∃ N₁, ∀ n > N₁, gS S (c (gS S) n) ≠ 1) :
    ∃ Y, 1 ≤ Y ∧ ∀ n s,
      (∏ p ∈ S, p).totient * (cocc (gS S) n s + Eg (gS S) n s) ≤
        (∏ p ∈ S, p) * Eg (gS S) n s + (∏ p ∈ S, p) * (∏ p ∈ S, p).totient +
          (∏ p ∈ S, p).totient * Y := by
  obtain ⟨N₁, hN₁⟩ := hfin
  have hR : 0 < ∏ p ∈ S, p := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero)
  refine ⟨N₁ + 1, by omega, fun n s => gen_density_bound hR (by omega) (fun m hm hcop => ?_) n s⟩
  have hle := c_le (g := gS S) m
  exact hN₁ m (by omega) (gS_eq_one_of_coprime hS hcop)

end FactorCounting.Gen
