import FactorCounting.Localised
import FactorCounting.NT.BrunSieve
import FactorCounting.MainOfF

/-!
# The window chain under a density hypothesis (notes/04 §32.2)

* `divisors_omega_card`: `#{e ∣ v : Ω e = j} ≤ C(Ω v, j)`.
* `omega_weight_sum`: `A · Σ_{e ∣ v, 1<e<v} (A Ω e)^{Ω e} ≤ 2 (A Ω v)^{Ω v}` for `A ≥ 2`.
* `mult_of_rec` (**multiplicity**): if `h v ≤ κ Σ_{e ∣ v, 1<e<v} h e + H₀` for all `v ≥ 2`, then
  `h v ≤ H₀ (A Ω v)^{Ω v}` with `A = 4κ + 4`. This replaces the `f_t(v) ≤ t^W` weight of §31.7(iii); the
  `(2Jτ)^Ω` form of `EffWindow` would cost `exp(L²)`.
* `Free m W y`: no prime `≤ 2^m` and no `w ∈ W` divides `y`.
* `free_count`: `#{y ∈ (a,a+H] : Free} ≥ H/(4B) - |W| (H/T + 1)` (from `brun_lower`, `w > T`).
* `winX_free_zero`, `winH_le` (**window inequality**): `winH ≤ κ winP + H₀` in the window `(T, N]` when the
  window terms (times `≤ N+1`) are never `Free` (supplied by `localised_count`).
-/

namespace FactorCounting

open ArithmeticFunction Finset NT
open scoped ArithmeticFunction.Omega

/-! ## Counting divisors by Ω -/

lemma divisors_omega_card (v j : ℕ) (hv : v ≠ 0) :
    ((v.divisors).filter (fun e => Ω e = j)).card ≤ (Ω v).choose j := by
  classical
  set M : Multiset ℕ := (v.primeFactorsList : Multiset ℕ)
  have hcard : (Multiset.powersetCard j M).toFinset.card ≤ (Ω v).choose j := by
    refine (Multiset.toFinset_card_le _).trans ?_
    rw [Multiset.card_powersetCard, Multiset.coe_card, ← cardFactors_apply]
  refine le_trans ?_ hcard
  refine card_le_card_of_injOn (fun e => (e.primeFactorsList : Multiset ℕ)) (fun e he => ?_) ?_
  · have he' := mem_filter.mp (mem_coe.mp he)
    rw [Nat.mem_divisors] at he'
    rw [mem_coe, Multiset.mem_toFinset, Multiset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · exact Multiset.coe_le.mpr (Nat.primeFactorsList_sublist_of_dvd he'.1.1 hv).subperm
    · rw [Multiset.coe_card, ← cardFactors_apply, he'.2]
  · intro a ha b hb hab
    have ha0 : a ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors (mem_filter.mp (mem_coe.mp ha)).1)
    have hb0 : b ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors (mem_filter.mp (mem_coe.mp hb)).1)
    have hp : a.primeFactorsList.Perm b.primeFactorsList := Quotient.exact hab
    rw [← Nat.prod_primeFactorsList ha0, ← Nat.prod_primeFactorsList hb0]
    exact hp.prod_eq

/-- `C(W,j) (A j)^j · A^(W-j) ≤ (A W)^W`. -/
lemma term_le (A W j : ℕ) (hj : j ≤ W) :
    (W.choose j) * (A * j) ^ j * A ^ (W - j) ≤ (A * W) ^ W := by
  have h1 : W.choose j ≤ W ^ (W - j) := by
    rw [← Nat.choose_symm hj]; exact Nat.choose_le_pow W (W - j)
  have h2 : (A * j) ^ j ≤ (A * W) ^ j := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hj) _
  calc W.choose j * (A * j) ^ j * A ^ (W - j) ≤ W ^ (W - j) * (A * W) ^ j * A ^ (W - j) := by
        gcongr
    _ = (A * W) ^ j * (A * W) ^ (W - j) := by rw [mul_pow A W (W - j)]; ring
    _ = (A * W) ^ W := by rw [← pow_add]; congr 1; omega

/-- `Σ_{j ∈ [1, W)} x^{W-j} ≤ 2x` for `0 ≤ x ≤ 1/2`. -/
lemma geo_sum (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    ∀ W, ∑ j ∈ Ico 1 W, x ^ (W - j) ≤ 2 * x := by
  intro W
  induction W with
  | zero => simp; linarith
  | succ W ih =>
    rcases Nat.eq_zero_or_pos W with rfl | hW
    · simp; linarith
    rw [sum_Ico_succ_top (by omega)]
    have h1 : ∑ j ∈ Ico 1 W, x ^ (W + 1 - j) = x * ∑ j ∈ Ico 1 W, x ^ (W - j) := by
      rw [mul_sum]; apply sum_congr rfl; intro j hj
      rw [mem_Ico] at hj
      rw [show W + 1 - j = (W - j) + 1 by omega, pow_succ]; ring
    rw [h1, show W + 1 - W = 1 by omega, pow_one]
    nlinarith [ih]

/-- **Weight sum.** For `A ≥ 2` and `v ≥ 2`, `A · Σ_{e ∣ v, 1<e<v} (A Ω e)^{Ω e} ≤ 2 (A Ω v)^{Ω v}`. -/
lemma omega_weight_sum (A : ℕ) (hA : 2 ≤ A) (v : ℕ) (hv : 2 ≤ v) :
    (A : ℝ) * ∑ e ∈ v.divisors.filter (fun e => 1 < e ∧ e < v), ((A * Ω e : ℕ) : ℝ) ^ (Ω e) ≤
      2 * ((A * Ω v : ℕ) : ℝ) ^ (Ω v) := by
  classical
  set W := Ω v
  set E := v.divisors.filter (fun e => 1 < e ∧ e < v)
  have hv0 : v ≠ 0 := by omega
  -- every e ∈ E has 1 ≤ Ω e < W
  have hΩ : ∀ e ∈ E, 1 ≤ Ω e ∧ Ω e < W := by
    intro e he
    simp only [E, mem_filter, Nat.mem_divisors] at he
    exact ⟨cardFactors_pos_iff_one_lt.mpr he.2.1,
      cardFactors_lt_of_dvd hv0 he.1.1 (by omega)⟩
  -- group by Ω
  have hgroup : ∑ e ∈ E, ((A * Ω e : ℕ) : ℝ) ^ (Ω e) ≤
      ∑ j ∈ Ico 1 W, ((W.choose j : ℕ) : ℝ) * ((A * j : ℕ) : ℝ) ^ j := by
    rw [← sum_fiberwise_of_maps_to (g := Ω) (t := Ico 1 W) (fun e he => by
      have := hΩ e he; simp only [mem_Ico]; omega)]
    apply sum_le_sum
    intro j _
    have hconst : ∑ e ∈ E with Ω e = j, ((A * Ω e : ℕ) : ℝ) ^ (Ω e) =
        ∑ e ∈ E with Ω e = j, ((A * j : ℕ) : ℝ) ^ j := by
      apply sum_congr rfl; intro e he; rw [(mem_filter.mp he).2]
    rw [hconst, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (E.filter (fun e => Ω e = j)).card ≤ (Ω v).choose j := by
      refine le_trans (card_le_card ?_) (divisors_omega_card v j hv0)
      intro e he; simp only [E, mem_filter] at he ⊢; exact ⟨he.1.1, he.2⟩
    exact_mod_cast this
  -- Σ_j C(W,j) (Aj)^j ≤ (AW)^W Σ_{j<W} A^{-(W-j)} ≤ (AW)^W · 2/A
  have hterm : ∀ j ∈ Ico 1 W, ((W.choose j : ℕ) : ℝ) * ((A * j : ℕ) : ℝ) ^ j ≤
      ((A * W : ℕ) : ℝ) ^ W * (1 / (A : ℝ)) ^ (W - j) := by
    intro j hj
    rw [mem_Ico] at hj
    have h := term_le A W j hj.2.le
    have hApos : (0 : ℝ) < A := by have : (2 : ℝ) ≤ A := by exact_mod_cast hA
                                   linarith
    have hR : ((W.choose j : ℕ) : ℝ) * ((A * j : ℕ) : ℝ) ^ j * (A : ℝ) ^ (W - j) ≤ ((A * W : ℕ) : ℝ) ^ W := by
      exact_mod_cast h
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
    exact hR
  have hgeo : ∑ j ∈ Ico 1 W, (1 / (A : ℝ)) ^ (W - j) ≤ 2 * (1 / (A : ℝ)) := by
    have hA' : (2 : ℝ) ≤ A := by exact_mod_cast hA
    apply geo_sum
    · positivity
    · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  calc (A : ℝ) * ∑ e ∈ E, ((A * Ω e : ℕ) : ℝ) ^ (Ω e)
      ≤ (A : ℝ) * ∑ j ∈ Ico 1 W, ((A * W : ℕ) : ℝ) ^ W * (1 / (A : ℝ)) ^ (W - j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hgroup.trans (sum_le_sum hterm)
    _ = (A : ℝ) * (((A * W : ℕ) : ℝ) ^ W * ∑ j ∈ Ico 1 W, (1 / (A : ℝ)) ^ (W - j)) := by rw [← mul_sum]
    _ ≤ (A : ℝ) * (((A * W : ℕ) : ℝ) ^ W * (2 * (1 / (A : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 2 * ((A * W : ℕ) : ℝ) ^ W := by
        have : (A : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ A := by exact_mod_cast hA
                                 linarith
        field_simp

/-- **Multiplicity from the recursion.** -/
theorem mult_of_rec (h : ℕ → ℕ) (κ H₀ : ℕ)
    (hrec : ∀ v, 2 ≤ v → h v ≤ κ * ∑ e ∈ v.divisors.filter (fun e => 1 < e ∧ e < v), h e + H₀) :
    ∀ v, 2 ≤ v → h v ≤ H₀ * ((4 * κ + 4) * Ω v) ^ (Ω v) := by
  set A := 4 * κ + 4
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv
  have hstep := hrec v hv
  have hE : ∀ e ∈ v.divisors.filter (fun e => 1 < e ∧ e < v), h e ≤ H₀ * (A * Ω e) ^ (Ω e) := by
    intro e he
    simp only [mem_filter] at he
    exact ih e he.2.2 (by omega)
  have hsum := sum_le_sum hE
  rw [← mul_sum] at hsum
  have hw := omega_weight_sum A (by omega) v hv
  have hW1 : 1 ≤ Ω v := cardFactors_pos_iff_one_lt.mpr (by omega)
  have hbig : (4 : ℝ) ≤ ((A * Ω v : ℕ) : ℝ) ^ (Ω v) := by
    have : 4 ≤ (A * Ω v) ^ (Ω v) := by
      have h4 : 4 * 1 ≤ A * Ω v := Nat.mul_le_mul (by omega) hW1
      calc 4 ≤ A * Ω v := by omega
        _ = (A * Ω v) ^ 1 := (pow_one _).symm
        _ ≤ (A * Ω v) ^ (Ω v) := Nat.pow_le_pow_right (by omega) hW1
    exact_mod_cast this
  -- real arithmetic
  set S := ∑ e ∈ v.divisors.filter (fun e => 1 < e ∧ e < v), (A * Ω e) ^ (Ω e)
  have hSR : (S : ℝ) = ∑ e ∈ v.divisors.filter (fun e => 1 < e ∧ e < v), ((A * Ω e : ℕ) : ℝ) ^ (Ω e) := by
    simp only [S]; push_cast; rfl
  rw [← hSR] at hw
  have hκ : (4 * (κ : ℝ)) ≤ A := by simp only [A]; push_cast; linarith
  have key : (κ : ℝ) * (H₀ * S) + H₀ ≤ H₀ * ((A * Ω v : ℕ) : ℝ) ^ (Ω v) := by
    have hH : (0 : ℝ) ≤ H₀ := by positivity
    have hS0 : (0 : ℝ) ≤ S := by positivity
    have h1 : 4 * (κ : ℝ) * S ≤ 2 * ((A * Ω v : ℕ) : ℝ) ^ (Ω v) := le_trans (by nlinarith) hw
    nlinarith
  have hstepR : (h v : ℝ) ≤ κ * (H₀ * S) + H₀ := by
    have : h v ≤ κ * (H₀ * S) + H₀ := hstep.trans (by gcongr)
    exact_mod_cast this
  have : (h v : ℝ) ≤ H₀ * ((A * Ω v : ℕ) : ℝ) ^ (Ω v) := hstepR.trans key
  exact_mod_cast this

/-! ## The free set and its density -/

/-- No prime `≤ 2^m` and no element of `W` divides `y`. -/
def Free (m : ℕ) (W : Finset ℕ) (y : ℕ) : Prop := (∀ p ∈ primesUpTo m, ¬ p ∣ y) ∧ ∀ w ∈ W, ¬ w ∣ y

instance (m : ℕ) (W : Finset ℕ) : DecidablePred (Free m W) := fun _ => by unfold Free; infer_instance

/-- **Density of the free set.** -/
theorem free_count {m r T : ℕ} (hm : 1 ≤ m) (hr : Odd r) (htail : (2 / 3 : ℝ) ^ (r + 1) * Bm m ^ 2 ≤ 1 / 2)
    (hT : 1 ≤ T) (W : Finset ℕ) (hW : ∀ w ∈ W, T < w) (a H : ℕ)
    (hH : 4 * Bm m * ((2 : ℝ) ^ m + 1) ^ r ≤ H) :
    (H : ℝ) / (4 * Bm m) - W.card * (H / T + 1) ≤ ((Ioc a (a + H)).filter (Free m W)).card := by
  classical
  have hrough := brun_lower hm hr htail a H hH
  have hsub : roughSet m a H ⊆ (Ioc a (a + H)).filter (Free m W) ∪
      W.biUnion (fun w => (Ioc a (a + H)).filter (fun y => w ∣ y)) := by
    intro y hy
    simp only [roughSet, mem_filter] at hy
    by_cases hw : ∃ w ∈ W, w ∣ y
    · obtain ⟨w, hwW, hwy⟩ := hw
      exact mem_union_right _ (mem_biUnion.mpr ⟨w, hwW, mem_filter.mpr ⟨hy.1, hwy⟩⟩)
    · push Not at hw
      exact mem_union_left _ (mem_filter.mpr ⟨hy.1, hy.2, hw⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hb := card_biUnion_le (s := W) (t := fun w => (Ioc a (a + H)).filter (fun y => w ∣ y))
  have hmult : ∀ w ∈ W, ((((Ioc a (a + H)).filter (fun y => w ∣ y)).card : ℕ) : ℝ) ≤ H / T + 1 := by
    intro w hw
    have hw1 : 1 ≤ w := by have := hW w hw; omega
    have h1 := mult_count a H w hw1
    rw [abs_le] at h1
    have hTw : (T : ℝ) ≤ w := by have := hW w hw; exact_mod_cast this.le
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have : (H : ℝ) / w ≤ H / T := div_le_div_of_nonneg_left (by positivity) hTpos hTw
    linarith
  have hsumR : (∑ w ∈ W, (((Ioc a (a + H)).filter (fun y => w ∣ y)).card : ℝ)) ≤ W.card * (H / T + 1) := by
    calc _ ≤ ∑ _w ∈ W, ((H : ℝ) / T + 1) := sum_le_sum hmult
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hcR : ((roughSet m a H).card : ℝ) ≤ ((Ioc a (a + H)).filter (Free m W)).card +
      ∑ w ∈ W, (((Ioc a (a + H)).filter (fun y => w ∣ y)).card : ℝ) := by
    have : (roughSet m a H).card ≤ ((Ioc a (a + H)).filter (Free m W)).card +
        ∑ w ∈ W, ((Ioc a (a + H)).filter (fun y => w ∣ y)).card := hc.trans (by gcongr)
    exact_mod_cast this
  linarith

/-! ## The window inequality -/

/-- Exceptional own visits vanish when no window term (times `≤ N+1`) is free. -/
lemma winX_free_zero {m T N v : ℕ} {W : Finset ℕ}
    (hnf : ∀ t, T < t → t ≤ N + 1 → ¬ Free m W (F t)) :
    winX (Free m W) T N v = 0 := by
  unfold winX
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro t ht ⟨-, hfree⟩
  obtain ⟨h1, h2⟩ := mem_Ico.mp ht
  exact hnf (t + 1) (by omega) (by omega) hfree

/-- **Window inequality.** -/
theorem winH_le {m r T N v : ℕ} (hm : 1 ≤ m) (hr : Odd r)
    (htail : (2 / 3 : ℝ) ^ (r + 1) * Bm m ^ 2 ≤ 1 / 2) (hT : 1 ≤ T) (hTN : T ≤ N) (hv : 2 ≤ v)
    (W : Finset ℕ) (hW : ∀ w ∈ W, T < w) (hWc : 16 * Bm m * W.card ≤ T)
    (hnf : ∀ t, T < t → t ≤ N + 1 → ¬ Free m W (F t)) (H₀ : ℕ)
    (hH₀ : 4 * Bm m * ((2 : ℝ) ^ m + 1) ^ r ≤ H₀) (hH₀' : 16 * Bm m * W.card ≤ H₀) :
    winH T N v ≤ ⌈8 * Bm m⌉₊ * winP T N v + H₀ := by
  classical
  set B := Bm m
  have hB := Bm_pos hm
  have hlen := window_length hT hTN hv
  have hhits := window_hits (Free m W) hT hTN hv
  rw [winX_free_zero hnf, add_zero] at hhits
  set L := winH T N v + winP T N v
  by_cases hL : (H₀ : ℝ) ≤ L
  · have hrange : Ioc (D T v) (D N v) = Ioc (D T v) (D T v + L) := by rw [hlen, add_assoc]
    rw [hrange] at hhits
    have hfc := free_count hm hr htail hT W hW (D T v) L (le_trans hH₀ hL)
    have hhitsR : (((Ioc (D T v) (D T v + L)).filter (Free m W)).card : ℝ) ≤ winP T N v := by
      exact_mod_cast hhits
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    -- |W| (L/T + 1) ≤ L/(8B)
    have hW1 : (W.card : ℝ) * (L / T) ≤ L / (16 * B) := by
      rw [mul_div_assoc', div_le_div_iff₀ hTR (by positivity)]
      have : (W.card : ℝ) * (16 * B) ≤ T := by linarith
      have hL0 : (0 : ℝ) ≤ L := by positivity
      nlinarith
    have hW2 : (W.card : ℝ) ≤ L / (16 * B) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hfree : (L : ℝ) / (8 * B) ≤ winP T N v := by
      have : (L : ℝ) / (4 * B) - L / (16 * B) - L / (16 * B) = L / (8 * B) := by field_simp; ring
      nlinarith
    have hceil : 8 * B ≤ (⌈8 * B⌉₊ : ℝ) := Nat.le_ceil _
    have hLle : (L : ℝ) ≤ 8 * B * winP T N v := by
      rw [div_le_iff₀ (by positivity)] at hfree; linarith
    have : (winH T N v : ℝ) ≤ ⌈8 * B⌉₊ * winP T N v := by
      have hL' : (L : ℝ) = winH T N v + winP T N v := by simp only [L]; push_cast; ring
      have hP0 : (0 : ℝ) ≤ winP T N v := by positivity
      nlinarith
    have : winH T N v ≤ ⌈8 * B⌉₊ * winP T N v := by exact_mod_cast this
    omega
  · push Not at hL
    have : (winH T N v : ℝ) ≤ H₀ := by
      have : (winH T N v : ℝ) ≤ L := by simp only [L]; push_cast; linarith [(Nat.cast_nonneg (winP T N v) : (0:ℝ) ≤ _)]
      linarith
    have : winH T N v ≤ H₀ := by exact_mod_cast this
    omega

end FactorCounting
