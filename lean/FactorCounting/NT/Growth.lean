import FactorCounting.NT.ExplicitPoly

/-!
# Growth comparisons for the final step (hgrow)

Mathlib only. `gVb`, `gBd` are verbatim copies of `Vb`, `Bd` in `MainOfF.lean`, so `Vb J k = gVb J k` and `Bd J k = gBd J k`
hold by `rfl`. The density parameter is `Kd N = 200 * (40 * Nat.log 2 (Nat.log 2 N)) = 8000 ℓ`, with `ℓ = log₂ log₂ N`.

* `gVb_le`: `gVb J k ≤ 2 ^ P J k`, where `P J x = x (x + J + 2) + 2`.
* `gBd_le`: `gBd J k ≤ 2 ^ P J (P J k)`.
* `eventually_mul_poly_le_two_pow`: for all `c C`, eventually `c (ℓ+1)^C + c ≤ 2^ℓ`.
* `hgrow_eventually`: for every `J`, eventually in `N`, every `k ≤ 8000 · log₂ log₂ N` has
  `gBd J k < 2 ^ (Nat.log 2 N / 10)`.
* `hgrow_Kd`: the same for `k = 200 * (40 * Nat.log 2 (Nat.log 2 N))`, in the `∀ J N0, ∃ N ≥ N0` form of `main_of_F`.
-/

namespace FactorCounting.NT.Growth

open Filter

/-- Verbatim copy of `MainOfF.Vb`. -/
def gVb (J k : ℕ) : ℕ := 2 + 2 ^ k * (2 * J * 2 ^ k) ^ k
/-- Verbatim copy of `MainOfF.Bd`. -/
def gBd (J k : ℕ) : ℕ := 2 + gVb J k * (2 * J * gVb J k) ^ (Nat.log 2 (gVb J k))

/-- The polynomial controlling the exponents. -/
def P (J x : ℕ) : ℕ := x * (x + J + 2) + 2

lemma P_mono (J : ℕ) {x y : ℕ} (h : x ≤ y) : P J x ≤ P J y := by
  unfold P; have := Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add_right h J) 2); omega

/-- `P (c s) ≤ P c · s²` for `s ≥ 1`. -/
lemma P_mul_le (J c s : ℕ) (hs : 1 ≤ s) : P J (c * s) ≤ P J c * s ^ 2 := by
  unfold P
  have h1 : (J + 2) * (c * s) ≤ (J + 2) * (c * s ^ 2) := by
    apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; nlinarith
  have h2 : 2 ≤ 2 * s ^ 2 := by nlinarith
  nlinarith

/-- `2 * J * 2^x ≤ 2^(1 + J + x)`. -/
lemma two_J_le (J x : ℕ) : 2 * J * 2 ^ x ≤ 2 ^ (1 + J + x) := by
  have hJ : J ≤ 2 ^ J := (Nat.lt_two_pow_self).le
  calc 2 * J * 2 ^ x ≤ 2 * 2 ^ J * 2 ^ x := by
        apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left 2 hJ
    _ = 2 ^ (1 + J + x) := by rw [pow_add, pow_add, pow_one]

/-- `2 + 2^A ≤ 2^(A+2)`. -/
lemma two_add_le (A : ℕ) : 2 + 2 ^ A ≤ 2 ^ (A + 2) := by
  have : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  rw [pow_add]; omega

lemma gVb_le (J k : ℕ) : gVb J k ≤ 2 ^ P J k := by
  unfold gVb P
  have hb : (2 * J * 2 ^ k) ^ k ≤ (2 ^ (1 + J + k)) ^ k := Nat.pow_le_pow_left (two_J_le J k) k
  calc 2 + 2 ^ k * (2 * J * 2 ^ k) ^ k ≤ 2 + 2 ^ k * (2 ^ (1 + J + k)) ^ k := by
        have := Nat.mul_le_mul_left (2 ^ k) hb; omega
    _ = 2 + 2 ^ (k * (k + J + 2)) := by
        rw [← pow_mul, ← pow_add]; congr 2; ring
    _ ≤ 2 ^ (k * (k + J + 2) + 2) := two_add_le _

lemma gBd_le (J k : ℕ) : gBd J k ≤ 2 ^ P J (P J k) := by
  set a := P J k
  have hV : gVb J k ≤ 2 ^ a := gVb_le J k
  have hlog : Nat.log 2 (gVb J k) ≤ a := by
    calc Nat.log 2 (gVb J k) ≤ Nat.log 2 (2 ^ a) := Nat.log_mono_right hV
      _ = a := Nat.log_pow (by norm_num) a
  have hbase : 2 * J * gVb J k ≤ 2 ^ (1 + J + a) := by
    calc 2 * J * gVb J k ≤ 2 * J * 2 ^ a := Nat.mul_le_mul_left _ hV
      _ ≤ 2 ^ (1 + J + a) := two_J_le J a
  have hpow : (2 * J * gVb J k) ^ (Nat.log 2 (gVb J k)) ≤ (2 ^ (1 + J + a)) ^ a := by
    calc (2 * J * gVb J k) ^ (Nat.log 2 (gVb J k)) ≤ (2 ^ (1 + J + a)) ^ (Nat.log 2 (gVb J k)) :=
          Nat.pow_le_pow_left hbase _
      _ ≤ (2 ^ (1 + J + a)) ^ a := Nat.pow_le_pow_right Nat.one_le_two_pow hlog
  unfold gBd
  calc 2 + gVb J k * (2 * J * gVb J k) ^ (Nat.log 2 (gVb J k)) ≤ 2 + 2 ^ a * (2 ^ (1 + J + a)) ^ a := by
        have := Nat.mul_le_mul hV hpow; omega
    _ = 2 + 2 ^ (a * (a + J + 2)) := by rw [← pow_mul, ← pow_add]; congr 2; ring
    _ ≤ 2 ^ (a * (a + J + 2) + 2) := two_add_le _
    _ = 2 ^ P J a := rfl

/-- Polynomial versus exponential: for all `c C`, eventually `c (ℓ+1)^C + c ≤ 2^ℓ`. -/
lemma eventually_mul_poly_le_two_pow (c C : ℕ) : ∃ L0, ∀ ℓ ≥ L0, c * (ℓ + 1) ^ C + c ≤ 2 ^ ℓ := by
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
  -- c (ℓ+1)^C ≤ 2^ℓ / 2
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
  -- c ≤ 2^ℓ / 2
  have hB : (c : ℝ) ≤ (2 : ℝ) ^ ℓ / 2 := by
    have h2 : 2 * c + 2 ≤ 2 ^ ℓ := le_trans hℓc (Nat.lt_two_pow_self).le
    have : ((2 * c + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h2
    push_cast at this; linarith
  have : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C + c ≤ (2 : ℝ) ^ ℓ := by linarith
  exact_mod_cast this

/-- hgrow at a given `N`, from any threshold `L0` for `10 D (ℓ+1)^4 + 10 D ≤ 2^ℓ`, `D = P J (P J 8000)`. -/
theorem hgrow_at (J L0 : ℕ) (hL0 : ∀ ℓ ≥ L0, 10 * P J (P J 8000) * (ℓ + 1) ^ 4 + 10 * P J (P J 8000) ≤ 2 ^ ℓ)
    (N : ℕ) (hN : 2 ^ (2 ^ (L0 + 1)) ≤ N) :
    ∀ k : ℕ, k ≤ 8000 * Nat.log 2 (Nat.log 2 N) → gBd J k < 2 ^ (Nat.log 2 N / 10) := by
  intro k hk
  set c2 := P J 8000
  set D := P J c2
  set L := Nat.log 2 N
  set ℓ := Nat.log 2 L
  have hLge : 2 ^ (L0 + 1) ≤ L := Nat.le_log_of_pow_le (by norm_num) hN
  have hℓ : L0 + 1 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hLge
  have hL0' : L ≠ 0 := by have := Nat.one_le_two_pow (n := L0 + 1); omega
  have h2ℓ : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 hL0'
  have hpoly := hL0 ℓ (by omega)
  -- exponent bound: P (P k) ≤ D (ℓ+1)^4
  set s := ℓ + 1
  have hs : 1 ≤ s := by omega
  have hk' : k ≤ 8000 * s := by omega
  have ha : P J k ≤ c2 * s ^ 2 := le_trans (P_mono J hk') (P_mul_le J 8000 s hs)
  have hb : P J (P J k) ≤ D * s ^ 4 := by
    calc P J (P J k) ≤ P J (c2 * s ^ 2) := P_mono J ha
      _ ≤ D * (s ^ 2) ^ 2 := P_mul_le J c2 (s ^ 2) (Nat.one_le_pow _ _ hs)
      _ = D * s ^ 4 := by ring
  have hexp : P J (P J k) < L / 10 := by
    have : 10 * (D * s ^ 4) + 10 * D ≤ L := by
      have e : 10 * D * (ℓ + 1) ^ 4 = 10 * (D * s ^ 4) := by ring
      rw [e] at hpoly
      exact le_trans hpoly h2ℓ
    have hD : 1 ≤ D := by unfold D P; omega
    have : 10 * (P J (P J k) + 1) ≤ L := by nlinarith
    omega
  calc gBd J k ≤ 2 ^ P J (P J k) := gBd_le J k
    _ < 2 ^ (L / 10) := Nat.pow_lt_pow_right (by norm_num) hexp

/-- **hgrow, uniform form.** For every `J`, eventually in `N`, every `k ≤ 8000 · log₂ log₂ N` has
`gBd J k < 2 ^ (log₂ N / 10)`. -/
theorem hgrow_eventually (J : ℕ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N ≥ N0 → ∀ k : ℕ, k ≤ 8000 * Nat.log 2 (Nat.log 2 N) →
      gBd J k < 2 ^ (Nat.log 2 N / 10) := by
  obtain ⟨L0, hL0⟩ := eventually_mul_poly_le_two_pow (10 * P J (P J 8000)) 4
  exact ⟨2 ^ (2 ^ (L0 + 1)), fun N hN => hgrow_at J L0 hL0 N hN⟩

/-- `10 · P J (P J 8000) ≤ 2^(62 + 2j)` when `J ≤ 2^j`. -/
lemma tenD_le (J j : ℕ) (hJ : J ≤ 2 ^ j) : 10 * P J (P J 8000) ≤ 2 ^ (62 + 2 * j) := by
  generalize hA : 2 ^ j = A at hJ
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have e : 2 ^ (62 + 2 * j) = 2 ^ 62 * A * A := by rw [pow_add, mul_comm 2 j, pow_mul, hA]; ring
  rw [e]
  have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have h62 : (2 : ℕ) ^ 62 = 4611686018427387904 := by norm_num
  have hc2 : P J 8000 ≤ 268435456 * A := by unfold P; nlinarith
  have hc2' : P J 8000 + J + 2 ≤ 268435459 * A := by omega
  have hprod : P J 8000 * (P J 8000 + J + 2) ≤ (268435456 * A) * (268435459 * A) := Nat.mul_le_mul hc2 hc2'
  have hAA : 1 ≤ A * A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [h62]
  show 10 * (P J 8000 * (P J 8000 + J + 2) + 2) ≤ 4611686018427387904 * A * A
  nlinarith

/-- **hgrow, explicit.** If `J ≤ 2^j` then for every `N ≥ 2^(2^(2^(2j + 16) + 1))` and every `k ≤ 8000 · log₂ log₂ N`,
`gBd J k < 2^(log₂ N / 10)`. -/
theorem hgrow_explicit (J j : ℕ) (hJ : J ≤ 2 ^ j) (N : ℕ) (hN : 2 ^ (2 ^ (2 ^ (2 * j + 16) + 1)) ≤ N) :
    ∀ k : ℕ, k ≤ 8000 * Nat.log 2 (Nat.log 2 N) → gBd J k < 2 ^ (Nat.log 2 N / 10) := by
  apply hgrow_at J (2 ^ (2 * j + 16)) _ N hN
  clear hN
  intro ℓ hℓ
  have hD : 4 + (62 + 2 * j) + 4 ≤ 2 ^ (j + 7) := by
    have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have e : 2 ^ (j + 7) = 2 ^ j * 128 := by rw [pow_add]; norm_num
    omega
  have hL : 2 ^ (2 * (j + 7) + 2) ≤ ℓ + 1 := by
    have e : 2 * (j + 7) + 2 = 2 * j + 16 := by ring
    rw [e]; omega
  exact Explicit.poly_le_two_pow' (10 * P J (P J 8000)) (62 + 2 * j) 4 (j + 7) ℓ (tenD_le J j hJ) hD hL

/-- **hgrow** in the form of `main_of_F`, with `K N = 200 * (40 * log₂ log₂ N)` and `b N = 2 ^ (log₂ N / 10)`. -/
theorem hgrow_Kd :
    ∀ J N0 : ℕ, ∃ N ≥ N0, gBd J (200 * (40 * Nat.log 2 (Nat.log 2 N))) < 2 ^ (Nat.log 2 N / 10) := by
  intro J N0
  obtain ⟨N1, h⟩ := hgrow_eventually J
  exact ⟨max N0 N1, le_max_left _ _, h _ (le_max_right _ _) _ (by omega)⟩

end FactorCounting.NT.Growth

#print axioms FactorCounting.NT.Growth.hgrow_eventually
#print axioms FactorCounting.NT.Growth.hgrow_Kd
#print axioms FactorCounting.NT.Growth.hgrow_explicit
