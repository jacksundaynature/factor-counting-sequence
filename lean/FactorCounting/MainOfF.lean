import FactorCounting.TheoremA

/-!
# The closing step: Theorem F implies the conjecture (notes/04 §23 + closing step)

* `two_pow_cardFactors_le`: `2^Ω(v) ≤ v` (`v ≥ 1`); `cardFactors_le_log`: `Ω(v) ≤ log₂ v`.
* `card_divisors_le_two_pow_cardFactors`: `τ(v) ≤ 2^Ω(v)`.
* `TheoremF K b`: for all large `N`, at least `b N` indices `n ∈ (0, N]` have `Ω(F n) < K N`.
* `Bd J k`: explicit bound: `V = 2 + 2^k (2J 2^k)^k`, `Bd J k = 2 + V (2 J V)^{log₂ V}`.
* `main_of_F`: if `TheoremF K b` and for every `J` there are arbitrarily large `N` with
  `Bd J (K N) < b N`, then every positive integer appears.
-/

namespace FactorCounting

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Splitting off the smallest prime factor. -/
lemma minFac_split {v : ℕ} (hv : 2 ≤ v) :
    v = v.minFac * (v / v.minFac) ∧ (v.minFac).Prime ∧ 1 ≤ v / v.minFac ∧ v / v.minFac < v ∧
      Ω v = Ω (v / v.minFac) + 1 := by
  have hp : (v.minFac).Prime := Nat.minFac_prime (by omega)
  have hdv := Nat.minFac_dvd v
  have heq : v = v.minFac * (v / v.minFac) := (Nat.mul_div_cancel' hdv).symm
  have hy : 1 ≤ v / v.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
  refine ⟨heq, hp, hy, Nat.div_lt_self (by omega) hp.one_lt, ?_⟩
  conv_lhs => rw [heq]
  rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_eq_one_iff_prime.mpr hp]
  ring

lemma two_pow_cardFactors_le {v : ℕ} (hv : v ≠ 0) : 2 ^ Ω v ≤ v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | h2
  · simp
  · obtain ⟨heq, hp, hy, hlt, hΩ⟩ := minFac_split h2
    have := ih _ hlt (by omega)
    rw [hΩ, pow_succ]
    calc 2 ^ Ω (v / v.minFac) * 2 ≤ (v / v.minFac) * v.minFac :=
          Nat.mul_le_mul this hp.two_le
      _ = v := by rw [mul_comm]; exact heq.symm

lemma cardFactors_le_log {v : ℕ} (hv : v ≠ 0) : Ω v ≤ Nat.log 2 v :=
  Nat.le_log_of_pow_le (by norm_num) (two_pow_cardFactors_le hv)

lemma card_divisors_le_two_pow_cardFactors {v : ℕ} (hv : v ≠ 0) : v.divisors.card ≤ 2 ^ Ω v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | h2
  · simp
  · obtain ⟨heq, hp, hy, hlt, hΩ⟩ := minFac_split h2
    set p := v.minFac
    set y := v / p
    have hsub : v.divisors ⊆ y.divisors ∪ y.divisors.image (p * ·) := by
      intro d hd
      have hdv := Nat.dvd_of_mem_divisors hd
      rw [Finset.mem_union, Finset.mem_image]
      by_cases hpd : p ∣ d
      · right
        obtain ⟨e, rfl⟩ := hpd
        refine ⟨e, Nat.mem_divisors.mpr ⟨?_, by omega⟩, rfl⟩
        rw [heq] at hdv
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdv
      · left
        refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
        have hcop : Nat.Coprime d p :=
          (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
        rw [heq] at hdv
        exact hcop.dvd_of_dvd_mul_left hdv
    have h1 := Finset.card_le_card hsub
    have h2' := Finset.card_union_le y.divisors (y.divisors.image (p * ·))
    have h3 : (y.divisors.image (p * ·)).card ≤ y.divisors.card := Finset.card_image_le
    have h4 := ih y hlt (by omega)
    rw [hΩ, pow_succ]
    omega

/-- Theorem F as a hypothesis: for all large `N`, at least `b N` indices `n ∈ (0, N]` have
`Ω(F n) < K N`. -/
def TheoremF (K b : ℕ → ℕ) : Prop :=
  ∃ N0, ∀ N ≥ N0, b N ≤ ((Finset.Ioc 0 N).filter (fun n => Ω (F n) < K N)).card

/-- The explicit bound of the closing step. -/
def Vb (J k : ℕ) : ℕ := 2 + 2 ^ k * (2 * J * 2 ^ k) ^ k
def Bd (J k : ℕ) : ℕ := 2 + Vb J k * (2 * J * Vb J k) ^ (Nat.log 2 (Vb J k))

/-- Under NOT-H2: a term with `Ω < k` (at time `n ≥ 1`) is followed by a term `≤ Vb J k`. -/
lemma succ_le_Vb {J : ℕ} (hJ : 1 ≤ J)
    (hA : ∀ n, 1 ≤ n → F (n + 1) ≤ 2 + (F n).divisors.card * (2 * J * (F n).divisors.card) ^ (Ω (F n)))
    {n k : ℕ} (hn : 1 ≤ n) (hk : Ω (F n) < k) : F (n + 1) ≤ Vb J k := by
  have h1 := hA n hn
  have hτ := card_divisors_le_two_pow_cardFactors (F_pos n).ne'
  have hτk : (F n).divisors.card ≤ 2 ^ k := hτ.trans (Nat.pow_le_pow_right (by norm_num) hk.le)
  have hb1 : 1 ≤ 2 * J * 2 ^ k := by have := Nat.one_le_two_pow (n := k); nlinarith
  have hpow : (2 * J * (F n).divisors.card) ^ (Ω (F n)) ≤ (2 * J * 2 ^ k) ^ k :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hτk) _).trans (Nat.pow_le_pow_right hb1 hk.le)
  unfold Vb
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul hτk hpow) 2)

/-- Under NOT-H2: the number of times `m ≤ M` with `F m ≤ V` is at most `2 + V (2JV)^{log₂ V}`. -/
lemma count_small_le {J : ℕ} (hJ : 1 ≤ J)
    (hocc : ∀ v, 2 ≤ v → ∀ N, occ N v ≤ (2 * J * v.divisors.card) ^ (Ω v)) (M V : ℕ) :
    ((Finset.range (M + 1)).filter (fun m => F m ≤ V)).card ≤
      2 + V * (2 * J * V) ^ (Nat.log 2 V) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := Finset.range (V + 1))]
  · -- each fiber is occ M v
    have hfib : ∀ v ∈ Finset.range (V + 1),
        (((Finset.range (M + 1)).filter (fun m => F m ≤ V)).filter (fun m => F m = v)).card
          ≤ occ M v := by
      intro v _
      unfold occ
      apply Finset.card_le_card
      intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1.1, hm.2⟩
    refine (Finset.sum_le_sum hfib).trans ?_
    -- split off v = 0, 1
    have h01 : ∀ v ∈ Finset.range (V + 1), occ M v ≤
        (if v < 2 then (if v = 1 then 2 else 0) else (2 * J * V) ^ (Nat.log 2 V)) := by
      intro v hv
      rw [Finset.mem_range] at hv
      split_ifs with h2 h1
      · subst h1
        unfold occ
        calc ((Finset.range (M + 1)).filter (fun j => F j = 1)).card
            ≤ ({0, 1} : Finset ℕ).card := by
              apply Finset.card_le_card; intro j hj
              simp only [Finset.mem_filter, Finset.mem_range] at hj
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_contra hc; exact F_ne_one (n := j) (by omega) hj.2
          _ ≤ 2 := Finset.card_le_two
      · have hv0 : v = 0 := by omega
        subst hv0
        unfold occ
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ h; have := F_pos j; omega
      · have hv2 : 2 ≤ v := by omega
        refine (hocc v hv2 M).trans ?_
        have hτ : v.divisors.card ≤ V := (Nat.card_divisors_le_self v).trans (by omega)
        have hΩ : Ω v ≤ Nat.log 2 V :=
          (cardFactors_le_log (by omega)).trans (Nat.log_mono_right (by omega))
        have hbase : 1 ≤ 2 * J * V := by
          have : 1 ≤ V := by omega
          nlinarith
        calc (2 * J * v.divisors.card) ^ (Ω v) ≤ (2 * J * V) ^ (Ω v) :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hτ) _
          _ ≤ (2 * J * V) ^ (Nat.log 2 V) := Nat.pow_le_pow_right hbase hΩ
    refine (Finset.sum_le_sum h01).trans ?_
    rw [Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul]
    have hc1 : ((Finset.range (V + 1)).filter (fun v => v < 2) |>.filter (fun v => v = 1)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb; omega
    have hc2 : ((Finset.range (V + 1)).filter (fun v => ¬ v < 2)).card ≤ V := by
      calc ((Finset.range (V + 1)).filter (fun v => ¬ v < 2)).card
          ≤ (Finset.Ico 2 (V + 1)).card := by
            apply Finset.card_le_card; intro v hv
            simp only [Finset.mem_filter, Finset.mem_range] at hv
            simp only [Finset.mem_Ico]; omega
        _ ≤ V := by simp
    have := Nat.mul_le_mul_right ((2 * J * V) ^ (Nat.log 2 V)) hc2
    have := Nat.mul_le_mul_right 2 hc1
    omega
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hm
    simp only [Finset.mem_coe, Finset.mem_range]
    omega

/-- **Closing step.** Theorem F with a sufficiently fast-growing `b` implies the conjecture. -/
theorem main_of_F (K b : ℕ → ℕ) (hF : TheoremF K b)
    (hgrow : ∀ J N0, ∃ N ≥ N0, Bd J (K N) < b N) : Main := by
  by_contra hm
  have h := notH2_of_not_main hm
  obtain ⟨J1, hJ1, hocc⟩ := occ_le_pow h
  obtain ⟨J2, hJ2, hA⟩ := theoremA h
  set J := max J1 J2
  have hJ : 1 ≤ J := le_trans hJ1 (le_max_left _ _)
  have hocc' : ∀ v, 2 ≤ v → ∀ N, occ N v ≤ (2 * J * v.divisors.card) ^ (Ω v) := by
    intro v hv N
    refine (hocc v hv N).trans (Nat.pow_le_pow_left ?_ _)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _))
  have hA' : ∀ n, 1 ≤ n → F (n + 1) ≤
      2 + (F n).divisors.card * (2 * J * (F n).divisors.card) ^ (Ω (F n)) := by
    intro n hn
    refine (hA n hn).trans ?_
    gcongr
    exact le_max_right _ _
  obtain ⟨N0, hN0⟩ := hF
  obtain ⟨N, hN, hlt⟩ := hgrow J N0
  set k := K N
  set V := Vb J k
  set S := (Finset.Ioc 0 N).filter (fun n => Ω (F n) < k)
  have hb := hN0 N hN
  -- injection n ↦ n+1 into small-valued times
  have hmaps : ∀ n ∈ S, n + 1 ∈ (Finset.range (N + 1 + 1)).filter (fun m => F m ≤ V) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, succ_le_Vb hJ hA' (by omega) hn.2⟩
  have hcard := Finset.card_le_card_of_injOn (fun n => n + 1) hmaps
    (fun a _ b _ hab => by simpa using hab)
  have hsmall := count_small_le hJ hocc' (N + 1) V
  have key : 2 + V * (2 * J * V) ^ (Nat.log 2 V) < b N := hlt
  have hb' : b N ≤ S.card := hb
  omega

/-- **Closing step, subsequence form.** It suffices to find, for every `J` and `N0`, one `N ≥ N0`
and `k, b` with `Bd J k < b ≤ #{n ∈ (0, N] : Ω(F n) < k}`. -/
theorem main_of_counts
    (h : ∀ J N0, ∃ N ≥ N0, ∃ k b, Bd J k < b ∧
      b ≤ ((Finset.Ioc 0 N).filter (fun n => Ω (F n) < k)).card) : Main := by
  by_contra hm
  have hN := notH2_of_not_main hm
  obtain ⟨J1, hJ1, hocc⟩ := occ_le_pow hN
  obtain ⟨J2, hJ2, hA⟩ := theoremA hN
  set J := max J1 J2
  have hJ : 1 ≤ J := le_trans hJ1 (le_max_left _ _)
  have hocc' : ∀ v, 2 ≤ v → ∀ N, occ N v ≤ (2 * J * v.divisors.card) ^ (Ω v) := by
    intro v hv N
    refine (hocc v hv N).trans (Nat.pow_le_pow_left ?_ _)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _))
  have hA' : ∀ n, 1 ≤ n → F (n + 1) ≤
      2 + (F n).divisors.card * (2 * J * (F n).divisors.card) ^ (Ω (F n)) := by
    intro n hn
    refine (hA n hn).trans ?_
    gcongr
    exact le_max_right _ _
  obtain ⟨N, -, k, b, hlt, hb⟩ := h J 0
  set V := Vb J k
  set S := (Finset.Ioc 0 N).filter (fun n => Ω (F n) < k)
  have hmaps : ∀ n ∈ S, n + 1 ∈ (Finset.range (N + 1 + 1)).filter (fun m => F m ≤ V) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, succ_le_Vb hJ hA' (by omega) hn.2⟩
  have hcard := Finset.card_le_card_of_injOn (fun n => n + 1) hmaps
    (fun a _ b _ hab => by simpa using hab)
  have hsmall := count_small_le hJ hocc' (N + 1) V
  have key : 2 + V * (2 * J * V) ^ (Nat.log 2 V) < b := hlt
  omega

end FactorCounting
