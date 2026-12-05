import FactorCounting.Multiplicity

/-!
# Theorem A (notes/04), in the form `(2Jτ)^Ω`, and Corollary B

* `E_le_sum`: `E N v ≤ ∑_{d ∣ v, 1 < d < v} occ N d`.
* `occ_le_pow` (under NOT-H2): there is `J ≥ 1` with `occ N v ≤ (2 J τ(v))^{Ω(v)}` for all `N`, `v ≥ 2`.
* `theoremA` (under NOT-H2): `F (n+1) ≤ 2 + τ(x) (2 J τ(x))^{Ω(x)}`, `x = F n`, for all `n ≥ 1`.
  (notes/04 has the sharper `3 (2JW)^{W+1}`; this weaker form already bounds `F (n+1)` by a
  function of `Ω(F n)` and `τ(F n)`.)
* `main_iff_omega_liminf` (**Corollary B**): every positive integer appears iff infinitely many
  terms have at most `K` prime factors (with multiplicity), for some `K`.
-/

namespace FactorCounting

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

lemma E_le_sum (N v : ℕ) (hv : v ≠ 0) :
    E N v ≤ ∑ d ∈ v.divisors.filter (fun d => 1 < d ∧ d < v), occ N d := by
  unfold E occ
  rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := v.divisors.filter (fun d => 1 < d ∧ d < v))]
  · apply Finset.sum_le_sum
    intro d _
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1.1, hj.2⟩
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨_, hd, hne, h1⟩ := hj
    have hpos := F_pos j
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hd, hv⟩, by omega, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne⟩

lemma card_divisors_mono {d v : ℕ} (hv : v ≠ 0) (hd : d ∣ v) :
    d.divisors.card ≤ v.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hv hd)

theorem occ_le_pow (h : NotH2) : ∃ J, 1 ≤ J ∧ ∀ v, 2 ≤ v → ∀ N,
    occ N v ≤ (2 * J * v.divisors.card) ^ (Ω v) := by
  obtain ⟨P, hP2, hP⟩ := occ_le_mul h
  refine ⟨P - 1, by omega, fun v => ?_⟩
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv N
  set J := P - 1
  set t := v.divisors.card
  set k := Ω v
  have ht : 1 ≤ t := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hk : 1 ≤ k := cardFactors_pos_iff_one_lt.mpr (by omega)
  have hJ : 1 ≤ J := by omega
  -- each proper divisor d > 1 has occ ≤ (2 J t)^(k-1)
  have hterm : ∀ d ∈ v.divisors.filter (fun d => 1 < d ∧ d < v), occ N d ≤ (2 * J * t) ^ (k - 1) := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdv, _⟩, h1, h2⟩ := hd
    have hrec := ih d h2 (by omega) N
    have hΩ : Ω d ≤ k - 1 := by
      have := cardFactors_lt_of_dvd (by omega) hdv (by omega); omega
    have hτ : d.divisors.card ≤ t := card_divisors_mono (by omega) hdv
    calc occ N d ≤ (2 * J * d.divisors.card) ^ (Ω d) := hrec
      _ ≤ (2 * J * t) ^ (Ω d) := Nat.pow_le_pow_left (by gcongr) _
      _ ≤ (2 * J * t) ^ (k - 1) := Nat.pow_le_pow_right (by positivity) hΩ
  have hsum : E N v ≤ t * (2 * J * t) ^ (k - 1) := by
    refine (E_le_sum N v (by omega)).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  have hmain := hP v hv N
  -- J (1 + t B) ≤ (2 J t)^k with B = (2Jt)^(k-1)
  set B := (2 * J * t) ^ (k - 1)
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by positivity)
  have hpow : (2 * J * t) ^ k = 2 * J * t * B := by
    simp only [B]; rw [← pow_succ']; congr 1; omega
  calc occ N v ≤ J * (1 + E N v) := hmain
    _ ≤ J * (1 + t * B) := by gcongr
    _ ≤ 2 * J * t * B := by
        have h1 : J ≤ J * (t * B) := Nat.le_mul_of_pos_right _ (by positivity)
        have e1 : J * (1 + t * B) = J + J * (t * B) := by ring
        have e2 : 2 * J * t * B = 2 * (J * (t * B)) := by ring
        omega
    _ = (2 * J * t) ^ k := hpow.symm

/-- **Theorem A** (form `(2Jτ)^Ω`). -/
theorem theoremA (h : NotH2) : ∃ J, 1 ≤ J ∧ ∀ n, 1 ≤ n →
    F (n + 1) ≤ 2 + (F n).divisors.card * (2 * J * (F n).divisors.card) ^ (Ω (F n)) := by
  obtain ⟨J, hJ, hocc⟩ := occ_le_pow h
  refine ⟨J, hJ, fun n hn => ?_⟩
  rw [F_succ_two_add hn]
  set x := F n
  have hx : x ≠ 0 := (F_pos n).ne'
  have hterm : ∀ d ∈ x.divisors.erase 1, occ n d ≤ (2 * J * x.divisors.card) ^ (Ω x) := by
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨h1, hdx, _⟩ := hd
    have hd2 : 2 ≤ d := by
      have := Nat.pos_of_dvd_of_pos hdx (Nat.pos_of_ne_zero hx); omega
    calc occ n d ≤ (2 * J * d.divisors.card) ^ (Ω d) := hocc d hd2 n
      _ ≤ (2 * J * x.divisors.card) ^ (Ω d) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (card_divisors_mono hx hdx)) _
      _ ≤ (2 * J * x.divisors.card) ^ (Ω x) := by
          apply Nat.pow_le_pow_right
          · have : 1 ≤ x.divisors.card :=
              Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx⟩
            positivity
          · rcases eq_or_ne d x with rfl | hne
            · exact le_rfl
            · exact (cardFactors_lt_of_dvd hx hdx hne).le
  have := Finset.sum_le_sum hterm
  rw [Finset.sum_const, smul_eq_mul] at this
  have hc : (x.divisors.erase 1).card ≤ x.divisors.card := Finset.card_erase_le
  have := Nat.mul_le_mul_right ((2 * J * x.divisors.card) ^ (Ω x)) hc
  omega

/-- **Corollary B.** Every positive integer appears iff, for some `K`, infinitely many terms have at
most `K` prime factors counted with multiplicity. -/
theorem main_iff_omega_liminf : Main ↔ ∃ K, ∀ N, ∃ n > N, Ω (F n) ≤ K := by
  constructor
  · intro hm
    refine ⟨1, fun N => ?_⟩
    obtain ⟨n, hn, fn⟩ := threeRecurs_of_main hm N
    refine ⟨n, hn, ?_⟩
    rw [fn, cardFactors_eq_one_iff_prime.mpr (by decide)]
  · rintro ⟨K, hK⟩
    by_contra hm
    obtain ⟨T, hT⟩ := omega_eventually_ge (notH2_of_not_main hm) (K + 1)
    obtain ⟨n, hn, hΩ⟩ := hK T
    have := hT n hn.le
    omega

end FactorCounting
