import FactorCounting.NT.ChebyshevSum

/-!
# An elementary lower-bound sieve (Brun's pure sieve with a Rankin tail), notes/04 §32.1

`P = primesUpTo m` (the primes `≤ 2^m`), `rough a H = #{x ∈ (a, a+H] : no p ∈ P divides x}`.

* `alt_choose`: `Σ_{j ≤ r} (-1)^j C(w,j) = (-1)^r C(w-1,r)` for `w ≥ 1`.
* `bonferroni`: for odd `r`, `rough ≥ Σ_{S ⊆ P, |S| ≤ r} (-1)^{|S|} #{x ∈ (a,a+H] : ∏S ∣ x}`.
* `mult_count_*`: `#{x ∈ (a,a+H] : d ∣ x} = H/d + θ`, `|θ| ≤ 1`.
* `prod_one_sub_eq`, `tail_le`, `V_ge`: `∏(1-1/p) = Σ_S (-1)^{|S|}/∏S`; the tail over `|S| > r` is
  `≤ (2/3)^{r+1} B`; `∏(1-1/p) ≥ 1/B`, with `B = 4 e^12 m^12` (`euler_prod_le`).
* `brun_lower`: if `r` is odd, `(2/3)^{r+1} B^2 ≤ 1/2` and `H ≥ 4 B (2^m+1)^r`, then `rough a H ≥ H/(4B)`.
No Möbius function, no Mertens: everything runs over `Finset.powerset`.
-/

namespace FactorCounting.NT

open Finset

/-- `B m = 4 e^12 m^12`. -/
noncomputable def Bm (m : ℕ) : ℝ := 4 * Real.exp 12 * (m : ℝ) ^ 12

lemma Bm_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Bm m := by
  unfold Bm; have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

lemma mem_primesUpTo {m p : ℕ} : p ∈ primesUpTo m ↔ p ≤ 2 ^ m ∧ p.Prime := by
  simp [primesUpTo, Nat.lt_succ_iff]

/-- The rough integers in `(a, a+H]`. -/
def roughSet (m a H : ℕ) : Finset ℕ :=
  (Ioc a (a + H)).filter (fun x => ∀ p ∈ primesUpTo m, ¬ p ∣ x)

/-- Truncated family. -/
def trunc (m r : ℕ) : Finset (Finset ℕ) := (primesUpTo m).powerset.filter (fun S => S.card ≤ r)

/-- Partial alternating binomial sums. -/
lemma alt_choose (w r : ℕ) (hw : 1 ≤ w) :
    ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * (w.choose j : ℤ) = (-1) ^ r * ((w - 1).choose r : ℤ) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast; ring

/-- Pointwise Bonferroni. -/
lemma pointwise {m r : ℕ} (hr : Odd r) (x : ℕ) :
    ∑ S ∈ trunc m r, (if (∏ p ∈ S, p) ∣ x then (-1 : ℤ) ^ S.card else 0) ≤
      if (∀ p ∈ primesUpTo m, ¬ p ∣ x) then 1 else 0 := by
  classical
  set P := primesUpTo m
  set Q := P.filter (fun p => p ∣ x)
  have hdiv : ∀ S ∈ P.powerset, ((∏ p ∈ S, p) ∣ x ↔ S ⊆ Q) := by
    intro S hS
    rw [mem_powerset] at hS
    constructor
    · intro h p hp
      exact mem_filter.mpr ⟨hS hp, (dvd_prod_of_mem _ hp).trans h⟩
    · intro h
      apply Finset.prod_primes_dvd
      · intro p hp; exact (mem_primesUpTo.mp (hS hp)).2.prime
      · intro p hp; exact (mem_filter.mp (h hp)).2
  have hsum : ∑ S ∈ trunc m r, (if (∏ p ∈ S, p) ∣ x then (-1 : ℤ) ^ S.card else 0) =
      ∑ S ∈ Q.powerset, (if S.card ≤ r then (-1 : ℤ) ^ S.card else 0) := by
    rw [← sum_filter, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [trunc, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hSP, hr'⟩, hd⟩
      exact ⟨(hdiv S (mem_powerset.mpr hSP)).mp hd, hr'⟩
    · rintro ⟨hSQ, hr'⟩
      have hSP : S ⊆ P := hSQ.trans (filter_subset _ _)
      exact ⟨⟨hSP, hr'⟩, (hdiv S (mem_powerset.mpr hSP)).mpr hSQ⟩
  have hpc := sum_powerset_apply_card (fun k => if k ≤ r then (-1 : ℤ) ^ k else 0) (x := Q)
  rw [hsum, hpc]
  set w := Q.card
  by_cases hw : w = 0
  · have hQ : Q = ∅ := card_eq_zero.mp hw
    have hrough : ∀ p ∈ P, ¬ p ∣ x := by
      intro p hp hpx
      have : p ∈ Q := mem_filter.mpr ⟨hp, hpx⟩
      rw [hQ] at this; simp at this
    rw [if_pos hrough, hw]; simp
  · have hw1 : 1 ≤ w := by omega
    -- reduce to the alternating sum up to r
    have hext : ∑ j ∈ range (w + 1), (w.choose j) • (if j ≤ r then (-1 : ℤ) ^ j else 0) =
        ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * (w.choose j : ℤ) := by
      have h1 : ∑ j ∈ range (w + 1), (w.choose j) • (if j ≤ r then (-1 : ℤ) ^ j else 0) =
          ∑ j ∈ range (w + r + 1), (w.choose j) • (if j ≤ r then (-1 : ℤ) ^ j else 0) := by
        apply sum_subset (range_subset_range.mpr (by omega))
        intro j _ hj
        rw [mem_range] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      have h2 : ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * (w.choose j : ℤ) =
          ∑ j ∈ range (w + r + 1), (w.choose j) • (if j ≤ r then (-1 : ℤ) ^ j else 0) := by
        apply sum_subset_zero_on_sdiff (range_subset_range.mpr (by omega))
        · intro j hj
          rw [mem_sdiff, mem_range, mem_range] at hj
          rw [if_neg (by omega)]; simp
        · intro j hj
          rw [mem_range] at hj
          rw [if_pos (by omega), nsmul_eq_mul]; ring
      rw [h1, h2]
    rw [hext, alt_choose w r hw1]
    obtain ⟨k, hk⟩ := hr
    have : (-1 : ℤ) ^ r = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
    rw [this]
    have h0 : (0 : ℤ) ≤ ((w - 1).choose r : ℤ) := by positivity
    split_ifs <;> linarith

/-- **Bonferroni lower bound.** -/
theorem bonferroni {m r : ℕ} (hr : Odd r) (a H : ℕ) :
    ∑ S ∈ trunc m r, (-1 : ℤ) ^ S.card *
        (((Ioc a (a + H)).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℤ) ≤
      ((roughSet m a H).card : ℤ) := by
  classical
  have h1 : ∀ S ∈ trunc m r, (-1 : ℤ) ^ S.card *
      (((Ioc a (a + H)).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℤ) =
      ∑ x ∈ Ioc a (a + H), (if (∏ p ∈ S, p) ∣ x then (-1 : ℤ) ^ S.card else 0) := by
    intro S _
    rw [card_filter]; push_cast
    rw [mul_sum]
    apply sum_congr rfl; intro x _
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ((roughSet m a H).card : ℤ) =
      ∑ x ∈ Ioc a (a + H), (if (∀ p ∈ primesUpTo m, ¬ p ∣ x) then (1 : ℤ) else 0) := by
    unfold roughSet; rw [card_filter]; push_cast; rfl
  rw [h2]
  exact sum_le_sum fun x _ => pointwise hr x

/-- Multiples of `d` in `(a, a+H]`, two-sided. -/
lemma mult_count (a H d : ℕ) (hd : 1 ≤ d) :
    |(((Ioc a (a + H)).filter (fun x => d ∣ x)).card : ℝ) - H / d| ≤ 1 := by
  classical
  have hsplit : (Ioc 0 (a + H)).filter (fun x => d ∣ x) =
      (Ioc 0 a).filter (fun x => d ∣ x) ∪ (Ioc a (a + H)).filter (fun x => d ∣ x) := by
    ext x; simp only [mem_filter, mem_Ioc, mem_union]; omega
  have hdisj : Disjoint ((Ioc 0 a).filter (fun x => d ∣ x)) ((Ioc a (a + H)).filter (fun x => d ∣ x)) := by
    rw [disjoint_left]; intro x h1 h2
    simp only [mem_filter, mem_Ioc] at h1 h2; omega
  have hc := card_union_of_disjoint hdisj
  rw [← hsplit, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hc
  set c := ((Ioc a (a + H)).filter (fun x => d ∣ x)).card
  have e1 := Nat.div_add_mod (a + H) d
  have e0 := Nat.div_add_mod a d
  have m1 := Nat.mod_lt (a + H) (show d > 0 by omega)
  have m0 := Nat.mod_lt a (show d > 0 by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have key : (d : ℝ) * c = H + ((a % d : ℕ) : ℝ) - (((a + H) % d : ℕ) : ℝ) := by
    have hm : d * ((a + H) / d) = d * (a / d) + d * c := by rw [hc, mul_add]
    have h4 : d * c + (a + H) % d = H + a % d := by omega
    have : ((d * c + (a + H) % d : ℕ) : ℝ) = ((H + a % d : ℕ) : ℝ) := by rw [h4]
    push_cast at this; linarith
  have hb1 : ((a % d : ℕ) : ℝ) < d := by exact_mod_cast m0
  have hb2 : (((a + H) % d : ℕ) : ℝ) < d := by exact_mod_cast m1
  have hp1 : (0 : ℝ) ≤ ((a % d : ℕ) : ℝ) := by positivity
  have hp2 : (0 : ℝ) ≤ (((a + H) % d : ℕ) : ℝ) := by positivity
  rw [abs_le]
  constructor
  · have : (H : ℝ) / d - 1 ≤ c := by rw [sub_le_iff_le_add, div_le_iff₀ hdR]; nlinarith
    linarith
  · have : (c : ℝ) ≤ H / d + 1 := by rw [← sub_le_iff_le_add, le_div_iff₀ hdR]; nlinarith
    linarith

/-- `∏(1 - 1/p) = Σ_S (-1)^{|S|}/∏S`. -/
lemma prod_one_sub_eq (P : Finset ℕ) :
    ∏ p ∈ P, (1 - 1 / (p : ℝ)) = ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) := by
  have := Finset.prod_add (fun p : ℕ => -1 / (p : ℝ)) (fun _ => (1 : ℝ)) P
  rw [show (∏ p ∈ P, (1 - 1 / (p : ℝ))) = ∏ p ∈ P, (-1 / (p : ℝ) + 1) by
    apply prod_congr rfl; intro p _; ring, this]
  apply sum_congr rfl; intro S _
  rw [prod_const_one, mul_one, prod_div_distrib, prod_const]

/-- `∏(1 + y/p) = Σ_S y^{|S|}/∏S`. -/
lemma prod_one_add_eq (P : Finset ℕ) (y : ℝ) :
    ∏ p ∈ P, (1 + y / (p : ℝ)) = ∑ S ∈ P.powerset, y ^ S.card / ∏ p ∈ S, (p : ℝ) := by
  have := Finset.prod_add (fun p : ℕ => y / (p : ℝ)) (fun _ => (1 : ℝ)) P
  rw [show (∏ p ∈ P, (1 + y / (p : ℝ))) = ∏ p ∈ P, (y / (p : ℝ) + 1) by
    apply prod_congr rfl; intro p _; ring, this]
  apply sum_congr rfl; intro S _
  rw [prod_const_one, mul_one, prod_div_distrib, prod_const]

lemma prod_pos_P {m : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo m) : 0 < ∏ p ∈ S, (p : ℝ) :=
  prod_pos fun p hp => by
    have := (mem_primesUpTo.mp (hS hp)).2.pos; exact_mod_cast this

lemma euler_le {m : ℕ} (hm : 1 ≤ m) : ∏ p ∈ primesUpTo m, ((p : ℝ) / (p - 3 / 2)) ≤ Bm m :=
  euler_prod_le hm

lemma factor_pos {m p : ℕ} (hp : p ∈ primesUpTo m) : (0 : ℝ) < (p : ℝ) - 3 / 2 := by
  have := (mem_primesUpTo.mp hp).2.two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  linarith

/-- `∏(1-1/p) ≥ 1/B`. -/
lemma V_ge {m : ℕ} (hm : 1 ≤ m) : 1 / Bm m ≤ ∏ p ∈ primesUpTo m, (1 - 1 / (p : ℝ)) := by
  have hE : 0 < ∏ p ∈ primesUpTo m, ((p : ℝ) / (p - 3 / 2)) :=
    prod_pos fun p hp => by
      have := factor_pos hp
      have : (0 : ℝ) < p := by linarith
      positivity
  have h1 : 1 / Bm m ≤ 1 / ∏ p ∈ primesUpTo m, ((p : ℝ) / (p - 3 / 2)) :=
    one_div_le_one_div_of_le hE (euler_le hm)
  refine h1.trans ?_
  rw [one_div, ← prod_inv_distrib]
  apply prod_le_prod
  · intro p hp; have := factor_pos hp; have : (0 : ℝ) < p := by linarith
    positivity
  · intro p hp
    have h := factor_pos hp
    have hp0 : (0 : ℝ) < p := by linarith
    rw [inv_div, div_le_iff₀ hp0]
    have : (1 - 1 / (p : ℝ)) * p = p - 1 := by field_simp
    linarith

/-- **Tail bound** (Rankin). -/
lemma tail_le {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∑ S ∈ (primesUpTo m).powerset.filter (fun S => ¬ S.card ≤ r), 1 / ∏ p ∈ S, (p : ℝ) ≤
      (2 / 3) ^ (r + 1) * Bm m := by
  set P := primesUpTo m
  have h1 : ∀ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ r),
      1 / ∏ p ∈ S, (p : ℝ) ≤ (2 / 3) ^ (r + 1) * ((3 / 2) ^ S.card / ∏ p ∈ S, (p : ℝ)) := by
    intro S hS
    rw [mem_filter, mem_powerset] at hS
    have hpos := prod_pos_P S hS.1
    have hk : (1 : ℝ) ≤ (2 / 3) ^ (r + 1) * (3 / 2) ^ S.card := by
      have : (3 / 2 : ℝ) ^ S.card = (3 / 2) ^ (r + 1) * (3 / 2) ^ (S.card - (r + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [this, ← mul_assoc, ← mul_pow]; norm_num
      exact one_le_pow₀ (by norm_num)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk hpos.le
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ r), (3 / 2 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ)
      ≤ ∑ S ∈ P.powerset, (3 / 2 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro S hS _
        have := prod_pos_P S (mem_powerset.mp hS); positivity
    _ = ∏ p ∈ P, (1 + (3 / 2) / (p : ℝ)) := (prod_one_add_eq P _).symm
    _ ≤ ∏ p ∈ P, ((p : ℝ) / (p - 3 / 2)) := by
        apply prod_le_prod
        · intro p hp; have := factor_pos hp; have : (0 : ℝ) < p := by linarith
          positivity
        · intro p hp
          have h := factor_pos hp
          have hp0 : (0 : ℝ) < p := by linarith
          rw [le_div_iff₀ h]
          have : (1 + 3 / 2 / (p : ℝ)) * (p - 3 / 2) = p - 9 / (4 * p) := by field_simp; ring
          rw [this]
          have : 0 < 9 / (4 * (p : ℝ)) := by positivity
          linarith
    _ ≤ Bm m := euler_le hm

/-- `#trunc ≤ (#P + 1)^r`. -/
lemma trunc_card (m r : ℕ) : ((trunc m r).card : ℝ) ≤ ((primesUpTo m).card + 1 : ℝ) ^ r := by
  set n := (primesUpTo m).card
  have h1 : (trunc m r).card = ∑ S ∈ (primesUpTo m).powerset, (if S.card ≤ r then 1 else 0) := by
    unfold trunc; rw [card_filter]
  have h2 : (trunc m r).card ≤ ∑ j ∈ range (r + 1), n ^ j := by
    rw [h1, sum_powerset_apply_card (fun k => if k ≤ r then 1 else 0) (x := primesUpTo m)]
    calc ∑ j ∈ range (n + 1), (n.choose j) • (if j ≤ r then 1 else 0)
        ≤ ∑ j ∈ range (n + r + 1), (n.choose j) • (if j ≤ r then 1 else 0) :=
          sum_le_sum_of_subset (range_subset_range.mpr (by omega))
      _ ≤ ∑ j ∈ range (n + r + 1), (if j ≤ r then n ^ j else 0) := by
          apply sum_le_sum; intro j _
          split_ifs
          · simpa using Nat.choose_le_pow n j
          · simp
      _ = ∑ j ∈ range (r + 1), n ^ j := by
          rw [← sum_filter]; congr 1; ext j; simp [Nat.lt_succ_iff]; omega
  have h3 : ∑ j ∈ range (r + 1), n ^ j ≤ (n + 1) ^ r := by
    rw [add_pow]
    calc ∑ j ∈ range (r + 1), n ^ j ≤ ∑ j ∈ range (r + 1), n ^ j * 1 ^ (r - j) * r.choose j := by
          apply sum_le_sum; intro j hj
          rw [mem_range] at hj
          have : 1 ≤ r.choose j := Nat.choose_pos (by omega)
          simp only [one_pow, mul_one]; exact Nat.le_mul_of_pos_right _ this
      _ = _ := rfl
  have : (trunc m r).card ≤ (n + 1) ^ r := h2.trans h3
  exact_mod_cast this

lemma primesUpTo_card (m : ℕ) : (primesUpTo m).card ≤ 2 ^ m := by
  calc (primesUpTo m).card ≤ ((range (2 ^ m + 1)).filter (fun p => 1 ≤ p)).card := by
        apply card_le_card; intro p hp
        simp only [primesUpTo, mem_filter, mem_range] at hp ⊢
        exact ⟨hp.1, hp.2.one_lt.le⟩
    _ = 2 ^ m := by
        rw [show (range (2 ^ m + 1)).filter (fun p => 1 ≤ p) = Icc 1 (2 ^ m) by
          ext p; simp [Nat.lt_succ_iff]; omega]
        simp

/-- **Elementary sieve lower bound.** -/
theorem brun_lower {m r : ℕ} (hm : 1 ≤ m) (hr : Odd r) (htail : (2 / 3 : ℝ) ^ (r + 1) * Bm m ^ 2 ≤ 1 / 2)
    (a H : ℕ) (hH : 4 * Bm m * ((2 : ℝ) ^ m + 1) ^ r ≤ H) :
    (H : ℝ) / (4 * Bm m) ≤ (roughSet m a H).card := by
  classical
  set P := primesUpTo m
  set B := Bm m
  have hB := Bm_pos hm
  -- integer Bonferroni, cast to ℝ
  have hbon := bonferroni (m := m) hr a H
  have hbonR : (∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card *
      (((Ioc a (a + H)).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℝ)) ≤ (roughSet m a H).card := by
    exact_mod_cast hbon
  -- each term ≥ (-1)^|S| H/∏S - 1
  have hterm : ∀ S ∈ trunc m r, (-1 : ℝ) ^ S.card * (H / ∏ p ∈ S, (p : ℝ)) - 1 ≤
      (-1 : ℝ) ^ S.card * (((Ioc a (a + H)).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℝ) := by
    intro S hS
    have hSP : S ⊆ P := mem_powerset.mp (mem_filter.mp hS).1
    have hd : 1 ≤ ∏ p ∈ S, p := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p hp =>
      (mem_primesUpTo.mp (hSP hp)).2.ne_zero)
    have hc := mult_count a H (∏ p ∈ S, p) hd
    push_cast at hc
    rw [abs_le] at hc
    rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h] <;> linarith [hc.1, hc.2]
  have hsum1 := sum_le_sum hterm
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum1
  -- main term: Σ_trunc (-1)^|S|/∏S ≥ V - tail
  have hsplit := sum_filter_add_sum_filter_not P.powerset (fun S => S.card ≤ r)
    (fun S => (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ))
  rw [← prod_one_sub_eq] at hsplit
  have htail_abs : ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ r), (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ)
      ≤ ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ r), 1 / ∏ p ∈ S, (p : ℝ) := by
    apply sum_le_sum; intro S hS
    have := prod_pos_P S (mem_powerset.mp (mem_filter.mp hS).1)
    apply div_le_div_of_nonneg_right _ this.le
    rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h] <;> norm_num
  have htl := tail_le hm r
  have hV := V_ge hm
  have hmain : ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) ≥ 1 / B - (2 / 3) ^ (r + 1) * B := by
    have : ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) =
        ∑ S ∈ P.powerset.filter (fun S => S.card ≤ r), (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) := rfl
    linarith
  have htail2 : (2 / 3 : ℝ) ^ (r + 1) * B ≤ 1 / (2 * B) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hHsum : ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card * (H / ∏ p ∈ S, (p : ℝ)) =
      H * ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) := by
    rw [mul_sum]; apply sum_congr rfl; intro S _; ring
  rw [hHsum] at hsum1
  have hcard := trunc_card m r
  have hPc : ((P.card : ℝ) + 1) ^ r ≤ ((2 : ℝ) ^ m + 1) ^ r := by
    apply pow_le_pow_left₀ (by positivity)
    have : (P.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast primesUpTo_card m
    linarith
  have hH0 : (0 : ℝ) ≤ H := by positivity
  have hmain' : H * (1 / (2 * B)) ≤ H * ∑ S ∈ trunc m r, (-1 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hH0
    have : 1 / B - 1 / (2 * B) = 1 / (2 * B) := by field_simp; ring
    linarith
  have hcnt : ((trunc m r).card : ℝ) ≤ H / (4 * B) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have : H * (1 / (2 * B)) = 2 * (H / (4 * B)) := by field_simp; ring
  linarith

end FactorCounting.NT
