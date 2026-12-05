import Mathlib

/-!
# Explicit polynomial-versus-exponential comparison

* `sq_le_two_pow`: `l^2 ≤ 2^l` for `l ≥ 4`.
* `poly_le_two_pow`: if `c ≤ 2^a` and `2^(C + a + 4) ≤ L` then `c (L+1)^C + c ≤ 2^L`.
  (No numeral is evaluated: all thresholds stay symbolic.)
-/

namespace FactorCounting.NT.Explicit

lemma sq_le_two_pow (l : ℕ) (hl : 4 ≤ l) : l ^ 2 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [pow_succ 2 l]
    nlinarith

theorem poly_le_two_pow (c a C L : ℕ) (hc : c ≤ 2 ^ a) (hL : 2 ^ (C + a + 4) ≤ L) :
    c * (L + 1) ^ C + c ≤ 2 ^ L := by
  set ℓ := Nat.log 2 (L + 1) with hℓdef
  have hℓ : C + a + 4 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h1 : L + 1 < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ ℓ ≤ L + 1 := Nat.pow_log_le_self 2 (by omega)
  have h3 : (L + 1) ^ C ≤ 2 ^ ((ℓ + 1) * C) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h1.le C
  have hX : 1 ≤ 2 ^ ((ℓ + 1) * C) := Nat.one_le_two_pow
  have h4 : c * (L + 1) ^ C + c ≤ 2 ^ (a + (ℓ + 1) * C + 1) := by
    have e : 2 ^ (a + (ℓ + 1) * C + 1) = 2 ^ a * 2 ^ ((ℓ + 1) * C) * 2 := by
      rw [pow_add, pow_add, pow_one]
    rw [e]
    have := Nat.mul_le_mul hc h3
    have h2a : 2 ^ a ≤ 2 ^ a * 2 ^ ((ℓ + 1) * C) := Nat.le_mul_of_pos_right _ hX
    calc c * (L + 1) ^ C + c ≤ 2 ^ a * 2 ^ ((ℓ + 1) * C) + 2 ^ a := Nat.add_le_add this hc
      _ ≤ 2 ^ a * 2 ^ ((ℓ + 1) * C) * 2 := by omega
  have hsq : ℓ ^ 2 ≤ 2 ^ ℓ := sq_le_two_pow ℓ (by omega)
  have h5 : a + (ℓ + 1) * C + 1 ≤ L := by
    have : ℓ * (C + a + 4) ≤ ℓ ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left ℓ hℓ
    nlinarith
  exact le_trans h4 (Nat.pow_le_pow_right (by norm_num) h5)


lemma two_mul_le_two_pow (x : ℕ) (hx : 1 ≤ x) : 2 * x ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih => rw [pow_succ]; omega

/-- Sharper threshold: if `c ≤ 2^a`, `C + a + 4 ≤ 2^d` and `2^(2d+2) ≤ L + 1`, then `c (L+1)^C + c ≤ 2^L`.
(The threshold is `L ≈ (C + a)^2`, not `2^(C + a)`.) -/
theorem poly_le_two_pow' (c a C d L : ℕ) (hc : c ≤ 2 ^ a) (hD : C + a + 4 ≤ 2 ^ d) (hL : 2 ^ (2 * d + 2) ≤ L + 1) :
    c * (L + 1) ^ C + c ≤ 2 ^ L := by
  set ℓ := Nat.log 2 (L + 1) with hℓdef
  have hℓ : 2 * d + 2 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hL
  have h1 : L + 1 < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ ℓ ≤ L + 1 := Nat.pow_log_le_self 2 (by omega)
  have h3 : (L + 1) ^ C ≤ 2 ^ ((ℓ + 1) * C) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h1.le C
  have hX : 1 ≤ 2 ^ ((ℓ + 1) * C) := Nat.one_le_two_pow
  have h4 : c * (L + 1) ^ C + c ≤ 2 ^ (a + (ℓ + 1) * C + 1) := by
    have e : 2 ^ (a + (ℓ + 1) * C + 1) = 2 ^ a * 2 ^ ((ℓ + 1) * C) * 2 := by
      rw [pow_add, pow_add, pow_one]
    rw [e]
    have := Nat.mul_le_mul hc h3
    have h2a : 2 ^ a ≤ 2 ^ a * 2 ^ ((ℓ + 1) * C) := Nat.le_mul_of_pos_right _ hX
    calc c * (L + 1) ^ C + c ≤ 2 ^ a * 2 ^ ((ℓ + 1) * C) + 2 ^ a := Nat.add_le_add this hc
      _ ≤ 2 ^ a * 2 ^ ((ℓ + 1) * C) * 2 := by omega
  -- 2^ℓ ≥ 2^d (ℓ + 2) ≥ (C + a + 4)(ℓ + 2)
  have hsplit : 2 ^ ℓ = 2 ^ d * 2 ^ (ℓ - d) := by rw [← pow_add]; congr 1; omega
  have hx : 2 * (ℓ - d) ≤ 2 ^ (ℓ - d) := two_mul_le_two_pow _ (by omega)
  have hℓ2 : ℓ + 2 ≤ 2 ^ (ℓ - d) := by omega
  have h5 : (C + a + 4) * (ℓ + 2) ≤ 2 ^ ℓ := by
    rw [hsplit]; exact Nat.mul_le_mul hD hℓ2
  have h6 : a + (ℓ + 1) * C + 1 ≤ L := by nlinarith
  exact le_trans h4 (Nat.pow_le_pow_right (by norm_num) h6)

end FactorCounting.NT.Explicit
