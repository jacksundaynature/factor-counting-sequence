import FactorCounting.Merge.OmegaStmt
import FactorCounting.Basic
import FactorCounting.MainOfF

/-!
# The Ω-world: counters, the rank lemma and the low-class bound (notes/05 §14, step 1, with `Y = 1`)

* `cl n = Ω (om n)` (the class), `Kc n k = #{j ≤ n : cl j ≤ k}` (the class counter).
* `om_succ`: `om (n+1) = Kc n (cl n)`.
* `Kc_hit`: the counter moves in unit steps; every intermediate value is attained at a visit to a class `≤ k`.
* `rank`: if no term after time `Tp` is prime, then `π (Kc N k) ≤ Kc N (k-1) + Tp` for `k ≥ 1`.
  (A prime `r` in the range of the class-`k` counter is the counter value at a visit either to a lower class,
  or to class `k` itself, whose successor is then the prime `r`, so the visit is before `Tp`.)
* `cheb`: `X ≤ 2 L π(X) + 8` for `X ≤ 2^L` (from Mathlib's `Chebyshev.pi_ge`).
* `low_bound`: `Kc N k ≤ (4L+1)^k (Tp + 10)` for `N + 1 ≤ 2^L`.
-/

namespace FactorCounting.Merge

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The class of the `n`-th term. -/
def cl (n : ℕ) : ℕ := Ω (om n)

/-- The class counter. -/
def Kc (n k : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => cl j ≤ k)).card

lemma om_succ_next (n : ℕ) : om (n + 1) = oNext (oPre n) := by
  simp [om, oPre]

lemma oPre_eq_map (n : ℕ) : oPre n = (List.range (n + 1)).map om := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    simp [oPre, om_succ_next]

lemma om_zero : om 0 = 1 := rfl

/-- **Successor formula.** -/
theorem om_succ (n : ℕ) : om (n + 1) = Kc n (cl n) := by
  rw [om_succ_next, oNext, show (oPre n).getLastD 1 = om n from rfl, oPre_eq_map,
    ← List.countP_eq_length_filter, List.countP_map, Kc]
  exact FactorCounting.countP_range_eq (fun j => cl j ≤ cl n) (n + 1)

lemma Kc_succ (n k : ℕ) : Kc (n + 1) k = Kc n k + if cl (n + 1) ≤ k then 1 else 0 := by
  unfold Kc
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma Kc_le (n k : ℕ) : Kc n k ≤ n + 1 := by
  unfold Kc; exact (Finset.card_filter_le _ _).trans (by simp)

lemma Kc_mono {a b : ℕ} (k : ℕ) (hab : a ≤ b) : Kc a k ≤ Kc b k := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [Kc_succ]; omega

lemma Kc_mono_k (n : ℕ) {k k' : ℕ} (h : k ≤ k') : Kc n k ≤ Kc n k' := by
  unfold Kc
  exact Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩

lemma cl_zero : cl 0 = 0 := by simp [cl, om_zero]

lemma Kc_zero (k : ℕ) : Kc 0 k = 1 := by
  unfold Kc
  rw [show Finset.range (0 + 1) = {0} by simp, Finset.filter_singleton, if_pos (by rw [cl_zero]; omega)]
  rfl

lemma om_one : om 1 = 1 := by rw [om_succ, Kc_zero]

lemma cl_one : cl 1 = 0 := by simp [cl, om_one]

lemma om_pos (n : ℕ) : 1 ≤ om n := by
  cases n with
  | zero => simp [om_zero]
  | succ n =>
    rw [om_succ]
    exact Finset.card_pos.mpr ⟨n, by simp⟩

lemma om_le (n : ℕ) : om n ≤ n + 1 := by
  cases n with
  | zero => simp [om_zero]
  | succ n => rw [om_succ]; exact (Kc_le n _).trans (by omega)

lemma two_le_om {n : ℕ} (hn : 2 ≤ n) : 2 ≤ om n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [om_succ]
  unfold Kc
  calc 2 = ({0, 1} : Finset ℕ).card := by simp
    _ ≤ _ := Finset.card_le_card fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases hj with rfl | rfl
      · exact ⟨by omega, by simp [cl_zero]⟩
      · exact ⟨by omega, by simp [cl_one]⟩

lemma cl_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ cl n :=
  cardFactors_pos_iff_one_lt.mpr (by have := two_le_om hn; omega)

lemma cl_le_log (n : ℕ) : cl n ≤ Nat.log 2 (n + 1) :=
  (FactorCounting.cardFactors_le_log (by have := om_pos n; omega)).trans
    (Nat.log_mono_right (om_le n))

lemma Kc_class_zero (N : ℕ) : Kc N 0 ≤ 2 := by
  unfold Kc
  calc ((Finset.range (N + 1)).filter (fun j => cl j ≤ 0)).card ≤ ({0, 1} : Finset ℕ).card :=
        Finset.card_le_card fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          have := cl_pos (n := j) (by omega); omega
    _ ≤ 2 := Finset.card_le_two

/-- **Counter hit.** -/
theorem Kc_hit {k s N y : ℕ} (hsN : s ≤ N) (hy1 : Kc s k < y) (hy2 : y ≤ Kc N k) :
    ∃ t, s < t ∧ t ≤ N ∧ cl t ≤ k ∧ Kc t k = y := by
  classical
  have ex : ∃ m, y ≤ Kc (s + m) k := ⟨N - s, by rw [show s + (N - s) = N by omega]; exact hy2⟩
  set m := Nat.find ex
  have hm : y ≤ Kc (s + m) k := Nat.find_spec ex
  have hm0 : m ≠ 0 := by intro h0; rw [h0] at hm; simp at hm; omega
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hprev : Kc (s + m') k < y := by
    have := Nat.find_min ex (show m' < m by omega); omega
  have hmN : m ≤ N - s := Nat.find_min' ex (by rw [show s + (N - s) = N by omega]; exact hy2)
  have hstep := Kc_succ (s + m') k
  rw [show s + m' + 1 = s + m by omega] at hstep
  have hcl : cl (s + m) ≤ k := by
    by_contra hnd; rw [if_neg hnd] at hstep; omega
  rw [if_pos hcl] at hstep
  exact ⟨s + m, by omega, by omega, hcl, by omega⟩

/-- **Rank lemma.** -/
theorem rank {Tp N k : ℕ} (hk : 1 ≤ k) (hCF : ∀ n > Tp, ¬ (om n).Prime) :
    Nat.primeCounting (Kc N k) ≤ Kc N (k - 1) + Tp := by
  classical
  set S := (Finset.range (N + 1)).filter (fun j => cl j ≤ k - 1) ∪ Finset.range Tp
  have hsub : Nat.primesLE (Kc N k) ⊆ S.image (fun i => Kc i k) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    obtain ⟨i, hi0, hiN, hcl, hKi⟩ := Kc_hit (k := k) (s := 0) (N := N) (y := p) (Nat.zero_le _)
      (by rw [Kc_zero]; exact hp.2.one_lt) hp.1
    refine Finset.mem_image.mpr ⟨i, ?_, hKi⟩
    rcases Nat.lt_or_eq_of_le hcl with hlt | heq
    · exact Finset.mem_union_left _ (by simp only [Finset.mem_filter, Finset.mem_range]; omega)
    · apply Finset.mem_union_right
      have hom : om (i + 1) = p := by rw [om_succ, heq, hKi]
      have : ¬ (i + 1 > Tp) := fun h => hCF (i + 1) h (hom ▸ hp.2)
      simp only [Finset.mem_range]; omega
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc (Nat.primesLE (Kc N k)).card ≤ (S.image (fun i => Kc i k)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ Kc N (k - 1) + Tp := by
        refine (Finset.card_union_le _ _).trans ?_
        simp [Kc]

/-- `(X+1)^2 ≤ 2^X` for `X ≥ 6`. -/
lemma sq_succ_le_two_pow (X : ℕ) (hX : 6 ≤ X) : (X + 1) ^ 2 ≤ 2 ^ X := by
  induction X, hX using Nat.le_induction with
  | base => norm_num
  | succ X hX ih =>
    rw [pow_succ 2 X]
    nlinarith

/-- **Chebyshev, integer form.** -/
lemma cheb {X L : ℕ} (hX : X ≤ 2 ^ L) : X ≤ 2 * L * Nat.primeCounting X + 8 := by
  by_cases h8 : X < 8
  · omega
  push Not at h8
  have hXr : (8 : ℝ) ≤ X := by exact_mod_cast h8
  have hpi := Chebyshev.pi_ge X
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hL : Real.log X ≤ L * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hX)
  have hsq : 2 * Real.log ((X : ℝ) + 1) ≤ X * Real.log 2 := by
    have e1 : 2 * Real.log ((X : ℝ) + 1) = Real.log (((X : ℝ) + 1) ^ 2) := by
      rw [Real.log_pow]; norm_num
    have e2 : (X : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ X) := by rw [Real.log_pow]
    rw [e1, e2]
    apply Real.log_le_log (by positivity)
    exact_mod_cast sq_succ_le_two_pow X (by omega)
  have hmul : (X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) ≤ Nat.primeCounting X * Real.log X := by
    rw [div_le_iff₀ hlogX] at hpi; exact_mod_cast hpi
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi0 : (0 : ℝ) ≤ Nat.primeCounting X := by positivity
  have h1 : (X : ℝ) * Real.log 2 ≤ 2 * L * Nat.primeCounting X * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hL hpi0
    nlinarith
  have h2 : (X : ℝ) ≤ 2 * L * Nat.primeCounting X := le_of_mul_le_mul_right h1 hl2
  have : X ≤ 2 * L * Nat.primeCounting X := by exact_mod_cast h2
  omega

/-- **Rank step.** -/
theorem rank_step {Tp N k L : ℕ} (hk : 1 ≤ k) (hCF : ∀ n > Tp, ¬ (om n).Prime) (hNL : N + 1 ≤ 2 ^ L) :
    Kc N k ≤ 2 * L * (Kc N (k - 1) + Tp) + 8 := by
  have h1 := cheb (X := Kc N k) (L := L) ((Kc_le N k).trans hNL)
  have h2 := rank (N := N) hk hCF
  have h3 : 2 * L * Nat.primeCounting (Kc N k) ≤ 2 * L * (Kc N (k - 1) + Tp) :=
    Nat.mul_le_mul_left _ h2
  omega

/-- **Low-class bound.** -/
theorem low_bound {Tp N L : ℕ} (hCF : ∀ n > Tp, ¬ (om n).Prime) (hNL : N + 1 ≤ 2 ^ L) :
    ∀ k, Kc N k ≤ (4 * L + 1) ^ k * (Tp + 10) := by
  intro k
  induction k with
  | zero => have := Kc_class_zero N; simp; omega
  | succ k ih =>
    have hs := rank_step (k := k + 1) (by omega) hCF hNL
    simp only [Nat.add_sub_cancel] at hs
    set A := (4 * L + 1) ^ k * (Tp + 10)
    have hA : Tp + 10 ≤ A := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    have : 2 * L * (Kc N k + Tp) + 8 ≤ (4 * L + 1) * A := by
      have : 2 * L * (Kc N k + Tp) ≤ 2 * L * (2 * A) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    calc Kc N (k + 1) ≤ (4 * L + 1) * A := hs.trans this
      _ = (4 * L + 1) ^ (k + 1) * (Tp + 10) := by simp only [A]; ring

end FactorCounting.Merge
