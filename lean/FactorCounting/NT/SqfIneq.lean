import Mathlib

/-!
# Two natural-number inequalities for the squarefree stage 2 (requested by the theory notes)

* `sqf_N1 (B q)`: eventually in `M`, `k! ≤ M` implies
  `(B (log₂ log₂ M + 2)) ^ (2 q (k+1)) ≤ M`.
* `sqf_N2 (q C)`: eventually in `M`, `k! ≤ C M` implies `2 ^ (4 q k) ≤ M`.

Both rest on `pow_sub_le_factorial`: `r ^ (k - r) ≤ k!` for `r ≤ k` (from `Nat.factorial_mul_pow_le_factorial`), applied with
`r = 2^(16 q)` (N2) or `r = A^(8q)`, `A = B (ℓ+2)` (N1); small `k` are handled by a polylog-versus-exponential comparison.
-/

namespace FactorCounting.NT.SqfIneq

open Filter

/-- `r ^ (k - r) ≤ k!` for `r ≤ k`. -/
lemma pow_sub_le_factorial (r k : ℕ) (hrk : r ≤ k) : r ^ (k - r) ≤ k.factorial := by
  have h := Nat.factorial_mul_pow_le_factorial (m := r) (n := k - r)
  rw [show r + (k - r) = k by omega] at h
  calc r ^ (k - r) ≤ (r + 1) ^ (k - r) := Nat.pow_le_pow_left (by omega) _
    _ ≤ r.factorial * (r + 1) ^ (k - r) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    _ ≤ k.factorial := h

/-- Polynomial versus exponential: for all `c C`, eventually `c (ℓ+1)^C + c ≤ 2^ℓ`. -/
lemma ev_poly (c C : ℕ) : ∃ L0, ∀ ℓ ≥ L0, c * (ℓ + 1) ^ C + c ≤ 2 ^ ℓ := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)) ^ C / (2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have ht1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ C / (2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hcpos : (0 : ℝ) < 1 / (4 * ((c : ℝ) + 1)) := by positivity
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds hcpos))
  refine ⟨max L1 (2 * c + 2), fun ℓ hℓ => ?_⟩
  have h1 := hL1 ℓ (le_trans (le_max_left _ _) hℓ)
  have hℓc : 2 * c + 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
  rw [div_lt_iff₀ hpos] at h1
  have hA : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / 2 := by
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have : ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
      rw [pow_succ] at h1
      have e : 1 / (4 * ((c : ℝ) + 1)) * ((2 : ℝ) ^ ℓ * 2) = (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
        field_simp; ring
      linarith
    calc (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (c : ℝ) * ((2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left this hc0
      _ ≤ (2 : ℝ) ^ ℓ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
          nlinarith
  have hB : (c : ℝ) ≤ (2 : ℝ) ^ ℓ / 2 := by
    have h2 : 2 * c + 2 ≤ 2 ^ ℓ := le_trans hℓc (Nat.lt_two_pow_self).le
    have : ((2 * c + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h2
    push_cast at this; linarith
  have : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C + c ≤ (2 : ℝ) ^ ℓ := by linarith
  exact_mod_cast this

/-- **(N2)** Eventually in `M`: `k! ≤ C M → 2^(4 q k) ≤ M`. -/
theorem sqf_N2 (q C : ℕ) : ∃ M0, ∀ M ≥ M0, ∀ k : ℕ, k.factorial ≤ C * M → 2 ^ (4 * q * k) ≤ M := by
  set r := 2 ^ (16 * q)
  refine ⟨max C (2 ^ (4 * q * (2 * r))), fun M hM k hk => ?_⟩
  have hMC : C ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : 2 ^ (4 * q * (2 * r)) ≤ M := le_trans (le_max_right _ _) hM
  by_cases hkr : 2 * r ≤ k
  · -- (2^(4qk))^2 = 2^(8qk) ≤ r^(k-r) ≤ k! ≤ C M ≤ M^2
    have h1 : 2 ^ (8 * q * k) ≤ r ^ (k - r) := by
      rw [show r = 2 ^ (16 * q) from rfl, ← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      obtain ⟨t, rfl⟩ : ∃ t, k = 2 * r + t := ⟨k - 2 * r, by omega⟩
      rw [show 2 * r + t - r = r + t by omega]
      nlinarith
    have h2 : r ^ (k - r) ≤ k.factorial := pow_sub_le_factorial r k (by omega)
    have h3 : (2 ^ (4 * q * k)) ^ 2 ≤ M ^ 2 := by
      calc (2 ^ (4 * q * k)) ^ 2 = 2 ^ (8 * q * k) := by rw [← pow_mul]; ring_nf
        _ ≤ k.factorial := le_trans h1 h2
        _ ≤ C * M := hk
        _ ≤ M * M := Nat.mul_le_mul_right M hMC
        _ = M ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h3
  · push Not at hkr
    calc 2 ^ (4 * q * k) ≤ 2 ^ (4 * q * (2 * r)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hkr.le)
      _ ≤ M := hM2

/-- **(N1)**, the stronger form: eventually in `M`, `k! ≤ M → (B (log₂ log₂ M + 2)) ^ (2 q (k+1)) ≤ M` (all `B`, `q`). -/
theorem sqf_N1' (B q : ℕ) : ∃ M0, ∀ M ≥ M0, ∀ k : ℕ, k.factorial ≤ M →
    (B * (Nat.log 2 (Nat.log 2 M) + 2)) ^ (2 * q * (k + 1)) ≤ M := by
  obtain ⟨L0, hL0⟩ := ev_poly (4 * q * (2 * B) ^ (8 * q + 1)) (8 * q + 1)
  refine ⟨2 ^ (2 ^ (L0 + 1)), fun M hM k hk => ?_⟩
  set L := Nat.log 2 M
  set ℓ := Nat.log 2 L
  set A := B * (ℓ + 2) with hAdef
  have hLge : 2 ^ (L0 + 1) ≤ L := Nat.le_log_of_pow_le (by norm_num) hM
  have hℓ : L0 + 1 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hLge
  have hL1 : L ≠ 0 := by have := Nat.one_le_two_pow (n := L0 + 1); omega
  have h2ℓ : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 hL1
  have hM1 : M ≠ 0 := by have := Nat.one_le_two_pow (n := 2 ^ (L0 + 1)); omega
  have h2L : 2 ^ L ≤ M := Nat.pow_log_le_self 2 hM1
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · -- B = 0: the left side is 0^e ≤ 1 ≤ M
    have hA0 : A = 0 := by rw [hAdef, hB0, zero_mul]
    rw [hA0]
    rcases Nat.eq_zero_or_pos (2 * q * (k + 1)) with he | he
    · rw [he, pow_zero]; omega
    · rw [Nat.zero_pow he]; omega
  have hA1 : 1 ≤ A := by rw [hAdef]; nlinarith
  set r := A ^ (8 * q) with hr
  by_cases hk2 : 2 * r ≤ k
  · -- A^(4qk) ≤ r^(k-r) ≤ k! ≤ M, and 2q(k+1) ≤ 4qk
    have h1 : A ^ (4 * q * k) ≤ r ^ (k - r) := by
      rw [hr, ← pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      obtain ⟨t, rfl⟩ : ∃ t, k = 2 * r + t := ⟨k - 2 * r, by omega⟩
      rw [show 2 * r + t - r = r + t by omega]
      nlinarith
    have h2 : r ^ (k - r) ≤ k.factorial := pow_sub_le_factorial r k (by omega)
    have hr1 : 1 ≤ r := Nat.one_le_pow _ _ hA1
    have hk1 : 1 ≤ k := by omega
    calc A ^ (2 * q * (k + 1)) ≤ A ^ (4 * q * k) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ M := le_trans h1 (le_trans h2 hk)
  · push Not at hk2
    -- A^(2q(k+1)) ≤ A^(4 q r) ≤ (2^A)^(4 q r) = 2^(4 q A^(8q+1)) ≤ 2^L ≤ M
    have hA2 : A < 2 ^ A := Nat.lt_two_pow_self
    have hexp : 2 * q * (k + 1) ≤ 4 * q * r := by nlinarith
    have hpolyA : 4 * q * A ^ (8 * q + 1) ≤ L := by
      have hp := hL0 ℓ (by omega)
      have hA' : A ≤ 2 * B * (ℓ + 1) := by rw [hAdef]; nlinarith
      have h9 : A ^ (8 * q + 1) ≤ (2 * B) ^ (8 * q + 1) * (ℓ + 1) ^ (8 * q + 1) := by
        calc A ^ (8 * q + 1) ≤ (2 * B * (ℓ + 1)) ^ (8 * q + 1) := Nat.pow_le_pow_left hA' _
          _ = (2 * B) ^ (8 * q + 1) * (ℓ + 1) ^ (8 * q + 1) := by rw [mul_pow]
      have : 4 * q * A ^ (8 * q + 1) ≤ 4 * q * (2 * B) ^ (8 * q + 1) * (ℓ + 1) ^ (8 * q + 1) := by
        calc 4 * q * A ^ (8 * q + 1) ≤ 4 * q * ((2 * B) ^ (8 * q + 1) * (ℓ + 1) ^ (8 * q + 1)) :=
              Nat.mul_le_mul_left _ h9
          _ = 4 * q * (2 * B) ^ (8 * q + 1) * (ℓ + 1) ^ (8 * q + 1) := by ring
      omega
    calc A ^ (2 * q * (k + 1)) ≤ A ^ (4 * q * r) := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ (2 ^ A) ^ (4 * q * r) := Nat.pow_le_pow_left hA2.le _
      _ = 2 ^ (4 * q * A ^ (8 * q + 1)) := by rw [← pow_mul, hr]; ring_nf
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hpolyA
      _ ≤ M := h2L

end FactorCounting.NT.SqfIneq

namespace FactorCounting.NT

/-- **(N1)** (namespace `FactorCounting.NT`, as requested). -/
theorem sqf_N1 (B q : ℕ) : ∃ M0, ∀ M ≥ M0, ∀ k : ℕ, k.factorial ≤ M →
    (B * (Nat.log 2 (Nat.log 2 M) + 2)) ^ (2 * q * (k + 1)) ≤ M := SqfIneq.sqf_N1' B q

/-- **(N2)** (namespace `FactorCounting.NT`, as requested). -/
theorem sqf_N2 (q C : ℕ) : ∃ M0, ∀ M ≥ M0, ∀ k : ℕ, k.factorial ≤ C * M → 2 ^ (4 * q * k) ≤ M :=
  SqfIneq.sqf_N2 q C

end FactorCounting.NT

#print axioms FactorCounting.NT.sqf_N1
#print axioms FactorCounting.NT.sqf_N2
