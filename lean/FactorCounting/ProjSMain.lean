import FactorCounting.ProjSRenewal
import FactorCounting.Sparse

/-!
# proj_S satisfies the conjecture for every finite set of primes (notes/05 Theorem 3.3)

Main results:
* `projS_some_class_recurs`: some class recurs (Part B: "every class finitely often" is absurd).
* `projS_classOne_recurs`: infinitely many terms are coprime to every prime of `S`.
* `projS_all_appear`: **every positive integer occurs in proj_S.**

Part B follows notes/05 3.3 (ii)–(v) with two simplifications:
the dense set is `A_k = {y : no p ∈ S has p^(k+1) ∣ y}` (union bound instead of CRT), and Step 2 is
a uniform bound over finite divisor-closed sets of smooth classes (no infinite series).
-/

namespace FactorCounting.Gen

open Finset

section PartB

variable {S : Finset ℕ}

/-- Visits after `T` up to `N` to classes dividing `t`. -/
def Uv (S : Finset ℕ) (T N t : ℕ) : ℕ :=
  ((Ico (T + 1) (N + 1)).filter (fun j => gS S (c (gS S) j) ∣ t)).card
/-- Visits to the class `t` itself. -/
def Vv (S : Finset ℕ) (T N t : ℕ) : ℕ :=
  ((Ico (T + 1) (N + 1)).filter (fun j => gS S (c (gS S) j) = t)).card
/-- Visits to strictly smaller classes dividing `t`. -/
def Wv (S : Finset ℕ) (T N t : ℕ) : ℕ :=
  ((Ico (T + 1) (N + 1)).filter (fun j => gS S (c (gS S) j) ∣ t ∧ gS S (c (gS S) j) ≠ t)).card

lemma Uv_eq (T N t : ℕ) : Uv S T N t = Vv S T N t + Wv S T N t := by
  unfold Uv Vv Wv
  rw [← card_union_of_disjoint]
  · congr 1; ext j
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : gS S (c (gS S) j) = t
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, h2 ▸ dvd_rfl⟩
      · exact ⟨h1, h2⟩
  · rw [disjoint_filter]; intro j _ h1 h2; exact h2.2 h1

lemma Uv_mono {T N N' : ℕ} (h : N ≤ N') (t : ℕ) : Uv S T N t ≤ Uv S T N' t := by
  unfold Uv
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_Ico] at hj ⊢
  exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩

lemma Dg_eq_add_Uv {T N : ℕ} (h : T ≤ N) (t : ℕ) :
    Dg (gS S) N t = Dg (gS S) T t + Uv S T N t := Dg_split t h

/-- Classes tend to infinity when every class occurs finitely often. -/
lemma classes_tend (hB : ∀ s, ∃ N, ∀ n > N, gS S (c (gS S) n) ≠ s) (B : ℕ) :
    ∃ T, ∀ n > T, B < gS S (c (gS S) n) := by
  obtain ⟨T, hT⟩ := eventually_avoid_set (range (B + 1)) (fun d _ => hB d)
  refine ⟨T, fun n hn => ?_⟩
  have := hT n hn
  simp only [mem_range, not_lt] at this
  omega

/-- **Step 1'** (counting form). If no term after `T` lies in `A_k`, then
`Vv ≤ ∑_{p ∈ S} ((Vv + Wv) / p^(k+1) + 1)`. -/
lemma step1 {T N k : ℕ} (hTN : T ≤ N)
    (hA : ∀ m > T, ¬ ∀ p ∈ S, ¬ p ^ (k + 1) ∣ c (gS S) m) (hS : ∀ p ∈ S, p.Prime) (t : ℕ) :
    Vv S T N t ≤ ∑ p ∈ S, ((Vv S T N t + Wv S T N t) / p ^ (k + 1) + 1) := by
  classical
  set a := Dg (gS S) T t
  set H := Uv S T N t
  have hH : H = Vv S T N t + Wv S T N t := Uv_eq T N t
  have hDN : Dg (gS S) N t = a + H := Dg_eq_add_Uv hTN t
  set I := Ico (a + 1) (a + 1 + H)
  have hI : I.card = H := by simp [I]
  set Q : ℕ → Prop := fun y => ∀ p ∈ S, ¬ p ^ (k + 1) ∣ y
  have hsplit := card_filter_add_card_filter_not (s := I) (p := Q)
  -- the complement of A_k is covered by multiples of the p^(k+1)
  have hneg : (I.filter (fun y => ¬ Q y)).card ≤ ∑ p ∈ S, (H / p ^ (k + 1) + 1) := by
    have hsub : I.filter (fun y => ¬ Q y) ⊆ S.biUnion (fun p => I.filter (fun y => p ^ (k + 1) ∣ y)) := by
      intro y hy
      simp only [mem_filter, Q, not_forall, not_not] at hy
      obtain ⟨hyI, p, hp, hpd⟩ := hy
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hyI, hpd⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun p hp => ?_))
    have := card_multiples_Ico_le (a + 1) H (p ^ (k + 1)) (pow_pos (hS p hp).pos _)
    simpa [I] using this
  -- A_k-elements of the counter range are hit at visits to strictly smaller classes
  have hpos : (I.filter Q).card ≤ Wv S T N t := by
    have hex : ∀ y ∈ I.filter Q, ∃ τ, T < τ ∧ τ ≤ N ∧ gS S (c (gS S) τ) ∣ t ∧ Dg (gS S) τ t = y := by
      intro y hy
      simp only [mem_filter, I, mem_Ico] at hy
      exact gen_counter_hit_exists hTN (by omega) (by omega)
    choose! τ hτ using hex
    have hmaps : ∀ y ∈ I.filter Q, τ y ∈ (Ico (T + 1) (N + 1)).filter
        (fun j => gS S (c (gS S) j) ∣ t ∧ gS S (c (gS S) j) ≠ t) := by
      intro y hy
      obtain ⟨h1, h2, h3, h4⟩ := hτ y hy
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, h3, fun hcl => ?_⟩
      have hval : c (gS S) (τ y + 1) = y := by rw [c_succ, hcl, h4]
      exact hA (τ y + 1) (by omega) (by rw [hval]; exact (mem_filter.mp hy).2)
    have hinj : Set.InjOn τ (I.filter Q : Set ℕ) := by
      intro a ha b hb hab
      rw [← (hτ a ha).2.2.2, ← (hτ b hb).2.2.2, hab]
    exact card_le_card_of_injOn τ hmaps hinj
  rw [← hH]
  omega

/-- Real form of Step 1': `Vv ≤ 2ε Wv + 2|S|` when `ε = ∑ 1/p^(k+1) ≤ 1/2`. -/
lemma step1_real {T N k : ℕ} (hTN : T ≤ N)
    (hA : ∀ m > T, ¬ ∀ p ∈ S, ¬ p ^ (k + 1) ∣ c (gS S) m) (hS : ∀ p ∈ S, p.Prime) (t : ℕ)
    (hε : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1) ≤ 1 / 2) :
    (Vv S T N t : ℝ) ≤ 2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1)) * Wv S T N t + 2 * S.card := by
  set ε := ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1)
  set v := Vv S T N t
  set w := Wv S T N t
  have h1 := step1 hTN hA hS t
  have h2 : (v : ℝ) ≤ ∑ p ∈ S, (((v + w : ℕ) : ℝ) / (p : ℝ) ^ (k + 1) + 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at this
    refine this.trans (sum_le_sum fun p hp => ?_)
    have hpk : (0 : ℝ) < (p : ℝ) ^ (k + 1) := by
      have := (hS p hp).pos; positivity
    have := Nat.cast_div_le (α := ℝ) (m := v + w) (n := p ^ (k + 1))
    push_cast at this ⊢
    linarith
  have h3 : ∑ p ∈ S, (((v + w : ℕ) : ℝ) / (p : ℝ) ^ (k + 1) + 1) = ((v : ℝ) + w) * ε + S.card := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
    push_cast
    congr 1
    apply sum_congr rfl; intro p _; ring
  rw [h3] at h2
  have hε0 : 0 ≤ ε := sum_nonneg fun p _ => by positivity
  have hv0 : (0 : ℝ) ≤ v := by positivity
  have hw0 : (0 : ℝ) ≤ w := by positivity
  nlinarith

lemma Wv_le_sum {D : Finset ℕ} (hclosed : ∀ t ∈ D, ∀ d, d ∣ t → d ∈ D) {T N t : ℕ} (ht : t ∈ D) :
    Wv S T N t ≤ ∑ t' ∈ D.filter (· ∣ t), Vv S T N t' := by
  unfold Wv Vv
  rw [card_eq_sum_card_fiberwise (f := fun j => gS S (c (gS S) j)) (t := D.filter (· ∣ t))]
  · apply sum_le_sum
    intro t' _
    apply card_le_card
    intro j hj
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1.1, hj.2⟩
  · intro j hj
    simp only [coe_filter, Set.mem_ofPred_eq] at hj
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨hclosed t ht _ hj.2.1, hj.2.1⟩

/-- Reciprocal sum over the multiples of `t'` in a set of smooth numbers. -/
lemma recip_multiples_le (hS : ∀ p ∈ S, p.Prime) {D : Finset ℕ} (hsm : ∀ t ∈ D, Smooth S t)
    {t' : ℕ} (ht' : 0 < t') :
    ∑ t ∈ D.filter (t' ∣ ·), (1 : ℝ) / t ≤ (1 / t') * 2 ^ S.card := by
  have hinj : Set.InjOn (· / t') (D.filter (t' ∣ ·) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
  have hsmooth : ∀ u ∈ (D.filter (t' ∣ ·)).image (· / t'), Smooth S u := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    have ht2 := (mem_filter.mp ht).2
    exact smooth_of_dvd (hsm t (mem_filter.mp ht).1) (Nat.div_dvd_of_dvd ht2)
  have hrec := recip_sum_le hS _ hsmooth
  rw [sum_image hinj] at hrec
  calc ∑ t ∈ D.filter (t' ∣ ·), (1 : ℝ) / t
      = ∑ t ∈ D.filter (t' ∣ ·), (1 / (t' : ℝ)) * (1 / ((t / t' : ℕ) : ℝ)) := by
        apply sum_congr rfl
        intro t ht
        have hd := (mem_filter.mp ht).2
        have hq : 0 < t / t' := by
          have := (hsm t (mem_filter.mp ht).1).1
          exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero this) hd) ht'
        rw [one_div_mul_one_div]
        congr 1
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
    _ = (1 / (t' : ℝ)) * ∑ t ∈ D.filter (t' ∣ ·), (1 / ((t / t' : ℕ) : ℝ)) := by rw [mul_sum]
    _ ≤ (1 / t') * 2 ^ S.card := by
        apply mul_le_mul_of_nonneg_left hrec (by positivity)

/-- Sum swap: `∑_{t∈D} Wv(t)/t ≤ 2^|S| ∑_{t∈D} Vv(t)/t`. -/
lemma sum_W_le (hS : ∀ p ∈ S, p.Prime) {D : Finset ℕ} (hsm : ∀ t ∈ D, Smooth S t)
    (hclosed : ∀ t ∈ D, ∀ d, d ∣ t → d ∈ D) (T N : ℕ) :
    ∑ t ∈ D, (Wv S T N t : ℝ) / t ≤ 2 ^ S.card * ∑ t ∈ D, (Vv S T N t : ℝ) / t := by
  classical
  calc ∑ t ∈ D, (Wv S T N t : ℝ) / t
      ≤ ∑ t ∈ D, ∑ t' ∈ D, (if t' ∣ t then (Vv S T N t' : ℝ) / t else 0) := by
        apply sum_le_sum
        intro t ht
        have h := Wv_le_sum (S := S) (T := T) (N := N) hclosed ht
        have h' : (Wv S T N t : ℝ) ≤ ∑ t' ∈ D.filter (· ∣ t), (Vv S T N t' : ℝ) := by
          exact_mod_cast h
        rw [← sum_filter]
        rw [← sum_div]
        exact div_le_div_of_nonneg_right h' (by positivity)
    _ = ∑ t' ∈ D, ∑ t ∈ D, (if t' ∣ t then (Vv S T N t' : ℝ) / t else 0) := sum_comm
    _ = ∑ t' ∈ D, (Vv S T N t' : ℝ) * ∑ t ∈ D.filter (t' ∣ ·), (1 : ℝ) / t := by
        apply sum_congr rfl
        intro t' _
        rw [mul_sum, sum_filter]
        apply sum_congr rfl
        intro t _
        split_ifs <;> ring
    _ ≤ ∑ t' ∈ D, (Vv S T N t' : ℝ) * ((1 / t') * 2 ^ S.card) := by
        apply sum_le_sum
        intro t' ht'
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact recip_multiples_le hS hsm (Nat.pos_of_ne_zero (hsm t' ht').1)
    _ = 2 ^ S.card * ∑ t ∈ D, (Vv S T N t : ℝ) / t := by
        rw [mul_sum]; apply sum_congr rfl; intro t _; ring

/-- **Step 2.** Uniform bound for `∑_{t ∈ D} Uv(t)/t` over finite divisor-closed sets of smooth
classes. -/
lemma step2 (hS : ∀ p ∈ S, p.Prime) {T N k : ℕ} (hTN : T ≤ N)
    (hA : ∀ m > T, ¬ ∀ p ∈ S, ¬ p ^ (k + 1) ∣ c (gS S) m)
    (hε : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1) ≤ 1 / 2)
    (hεZ : 2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1)) * 2 ^ S.card ≤ 1 / 2)
    {D : Finset ℕ} (hsm : ∀ t ∈ D, Smooth S t) (hclosed : ∀ t ∈ D, ∀ d, d ∣ t → d ∈ D) :
    ∑ t ∈ D, (Uv S T N t : ℝ) / t ≤ (1 + 2 ^ S.card) * (4 * S.card * 2 ^ S.card) := by
  set ε := ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1)
  set Z : ℝ := 2 ^ S.card
  set Vs := ∑ t ∈ D, (Vv S T N t : ℝ) / t
  set Ws := ∑ t ∈ D, (Wv S T N t : ℝ) / t
  have hW : Ws ≤ Z * Vs := sum_W_le hS hsm hclosed T N
  have hrec : ∑ t ∈ D, (1 : ℝ) / t ≤ Z := recip_sum_le hS D hsm
  have hV : Vs ≤ 2 * ε * Ws + 2 * S.card * Z := by
    have : Vs ≤ ∑ t ∈ D, (2 * ε * ((Wv S T N t : ℝ) / t) + 2 * S.card * ((1 : ℝ) / t)) := by
      apply sum_le_sum
      intro t ht
      have h1 := step1_real hTN hA hS t hε
      have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (hsm t ht).1
      rw [div_le_iff₀ htpos]
      have : (2 * ε * ((Wv S T N t : ℝ) / t) + 2 * S.card * ((1 : ℝ) / t)) * t =
          2 * ε * Wv S T N t + 2 * S.card := by field_simp
      rw [this]; exact h1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
    have hε0 : 0 ≤ ε := sum_nonneg fun p _ => by positivity
    nlinarith
  have hVs0 : 0 ≤ Vs := sum_nonneg fun t _ => by positivity
  have hWs0 : 0 ≤ Ws := sum_nonneg fun t _ => by positivity
  have hε0 : 0 ≤ ε := sum_nonneg fun p _ => by positivity
  have hVs : Vs ≤ 4 * S.card * Z := by nlinarith
  have hU : ∑ t ∈ D, (Uv S T N t : ℝ) / t = Vs + Ws := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro t _
    rw [Uv_eq]; push_cast; ring
  rw [hU]
  have hZ0 : (0 : ℝ) ≤ Z := by positivity
  nlinarith

/-- Few classes can have a large count relative to their size. -/
lemma bad_card (hS : ∀ p ∈ S, p.Prime) {T N k : ℕ} (hTN : T ≤ N)
    (hA : ∀ m > T, ¬ ∀ p ∈ S, ¬ p ^ (k + 1) ∣ c (gS S) m)
    (hε : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1) ≤ 1 / 2)
    (hεZ : 2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1)) * 2 ^ S.card ≤ 1 / 2)
    {E : Finset ℕ} (hE : ∀ t ∈ E, Smooth S t ∧ t < 3 * Uv S T N t) :
    (E.card : ℝ) ≤ 3 * ((1 + 2 ^ S.card) * (4 * S.card * 2 ^ S.card)) := by
  classical
  set D := E.biUnion Nat.divisors
  have hsm : ∀ t ∈ D, Smooth S t := by
    intro t ht
    obtain ⟨u, hu, htu⟩ := mem_biUnion.mp ht
    exact smooth_of_dvd (hE u hu).1 (Nat.dvd_of_mem_divisors htu)
  have hclosed : ∀ t ∈ D, ∀ d, d ∣ t → d ∈ D := by
    intro t ht d hd
    obtain ⟨u, hu, htu⟩ := mem_biUnion.mp ht
    have hu0 := (hE u hu).1.1
    exact mem_biUnion.mpr ⟨u, hu, Nat.mem_divisors.mpr ⟨hd.trans (Nat.dvd_of_mem_divisors htu), hu0⟩⟩
  have hED : E ⊆ D := by
    intro u hu
    exact mem_biUnion.mpr ⟨u, hu, Nat.mem_divisors_self u (hE u hu).1.1⟩
  have h2 := step2 hS hTN hA hε hεZ hsm hclosed
  have h3 : ∑ t ∈ E, (Uv S T N t : ℝ) / t ≤ ∑ t ∈ D, (Uv S T N t : ℝ) / t :=
    sum_le_sum_of_subset_of_nonneg hED (fun _ _ _ => by positivity)
  have h4 : (E.card : ℝ) / 3 ≤ ∑ t ∈ E, (Uv S T N t : ℝ) / t := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_div]
    apply sum_le_sum
    intro t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (hE t ht).1.1
    have hlt : (t : ℝ) < 3 * Uv S T N t := by exact_mod_cast (hE t ht).2
    rw [le_div_iff₀ htpos]; push_cast; linarith
  linarith

/-- The bad classes are bounded. -/
lemma bad_bounded (hS : ∀ p ∈ S, p.Prime) {T k : ℕ}
    (hA : ∀ m > T, ¬ ∀ p ∈ S, ¬ p ^ (k + 1) ∣ c (gS S) m)
    (hε : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1) ≤ 1 / 2)
    (hεZ : 2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1)) * 2 ^ S.card ≤ 1 / 2) :
    ∃ X, ∀ t, Smooth S t → X ≤ t → ∀ N, T ≤ N → 3 * Uv S T N t ≤ t := by
  classical
  by_contra hcon
  push Not at hcon
  have build : ∀ m, ∃ (E : Finset ℕ) (N : ℕ), E.card = m ∧ T ≤ N ∧
      ∀ t ∈ E, Smooth S t ∧ t < 3 * Uv S T N t := by
    intro m
    induction m with
    | zero => exact ⟨∅, T, by simp, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨E, N, hcard, hTN, hE⟩ := ih
      obtain ⟨t, hts, htX, N', hTN', hbad⟩ := hcon (E.sup id + 1)
      have htE : t ∉ E := by
        intro htE
        have := le_sup (f := id) htE
        simp at this; omega
      refine ⟨insert t E, max N N', by rw [card_insert_of_notMem htE, hcard], by omega, ?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hts, lt_of_lt_of_le hbad (by have := Uv_mono (S := S) (T := T) (le_max_right N N') u; omega)⟩
      · obtain ⟨h1, h2⟩ := hE u hu
        exact ⟨h1, lt_of_lt_of_le h2 (by have := Uv_mono (S := S) (T := T) (le_max_left N N') u; omega)⟩
  set B := 3 * ((1 + (2 : ℝ) ^ S.card) * (4 * S.card * 2 ^ S.card))
  obtain ⟨E, N, hcard, hTN, hE⟩ := build (⌈B⌉₊ + 1)
  have := bad_card hS hTN hA hε hεZ hE
  rw [hcard] at this
  push_cast at this
  have := Nat.le_ceil B
  linarith

/-- **Part B.** In proj_S some class recurs. -/
theorem projS_some_class_recurs (hS : ∀ p ∈ S, p.Prime) :
    ∃ s, ∀ N, ∃ n > N, gS S (c (gS S) n) = s := by
  by_contra hcon
  push Not at hcon
  -- choose k
  set Z : ℕ := 2 ^ S.card
  set k := 4 * Z * (S.card + 1)
  set ε := ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (k + 1)
  have hZpos : (1 : ℝ) ≤ Z := by exact_mod_cast Nat.one_le_two_pow
  have hεle : ε ≤ S.card / (2 : ℝ) ^ (k + 1) := by
    have : ε ≤ ∑ _p ∈ S, (1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      apply sum_le_sum; intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by norm_num) hp2 _
    rw [sum_const, nsmul_eq_mul] at this
    rw [mul_one_div] at this; exact this
  have hpow : (4 * (Z : ℝ) * (S.card + 1)) ≤ (2 : ℝ) ^ (k + 1) := by
    have : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self).le
    have h' : ((k : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast this
    have hk : (k : ℝ) = 4 * Z * (S.card + 1) := by simp [k]
    linarith
  have hε4 : ε * (4 * Z) ≤ 1 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [le_div_iff₀ h2pos] at hεle
    have hε0 : 0 ≤ ε := sum_nonneg fun p _ => by positivity
    nlinarith
  have hε : ε ≤ 1 / 2 := by nlinarith
  have hεZ : 2 * ε * (2 : ℝ) ^ S.card ≤ 1 / 2 := by
    have : ((Z : ℕ) : ℝ) = (2 : ℝ) ^ S.card := by simp [Z]
    rw [← this]; nlinarith
  -- choose T: all classes after T exceed R^k
  set R := ∏ p ∈ S, p
  have hR : 0 < R := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero)
  obtain ⟨T, hT⟩ := classes_tend hcon (R ^ k)
  have hA : ∀ m > T, ¬ ∀ p ∈ S, ¬ p ^ (k + 1) ∣ c (gS S) m := by
    intro m hm hfree
    have hd := gS_dvd_pow_of_free hfree
    have := Nat.le_of_dvd (pow_pos hR k) hd
    have := hT m hm
    omega
  obtain ⟨X, hX⟩ := bad_bounded hS hA hε hεZ
  obtain ⟨T1, hT1⟩ := classes_tend hcon (X + 3 * (T + 1))
  set T2 := max T1 T
  -- strict decrease of classes after T2
  have hdec : ∀ n > T2, gS S (c (gS S) (n + 1)) < gS S (c (gS S) n) := by
    intro n hn
    set s := gS S (c (gS S) n)
    have hs := hT1 n (by omega)
    have hsm : Smooth S s := gS_smooth hS _
    have hUb := hX s hsm (by omega) n (by omega)
    have hc : c (gS S) (n + 1) = Dg (gS S) T s + Uv S T n s := by
      rw [c_succ, Dg_eq_add_Uv (S := S) (T := T) (N := n) (by omega)]
    have hDT := Dg_le (g := gS S) T s
    have hle := gS_le hS (c_pos (g := gS S) (n + 1)).ne'
    omega
  have hdesc : ∀ j, gS S (c (gS S) (T2 + 1 + j)) + j ≤ gS S (c (gS S) (T2 + 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hdec (T2 + 1 + j) (by omega)
      rw [show T2 + 1 + (j + 1) = T2 + 1 + j + 1 by ring]
      omega
  have := hdesc (gS S (c (gS S) (T2 + 1)) + 1)
  omega

/-- **Theorem (notes/05 Thm 3.3).** In proj_S infinitely many terms are coprime to `S`. -/
theorem projS_classOne_recurs (hS : ∀ p ∈ S, p.Prime) :
    ∀ N, ∃ n > N, gS S (c (gS S) n) = 1 :=
  classOne_of_class_recurs hS (projS_some_class_recurs hS)

/-- **Theorem (notes/05 Thm 3.3).** For every finite set `S` of primes, every positive integer
occurs in proj_S. -/
theorem projS_all_appear (hS : ∀ p ∈ S, p.Prime) :
    ∀ k, 1 ≤ k → ∃ n, c (gS S) n = k :=
  (projS_all_iff hS).mpr (projS_classOne_recurs hS)

end PartB

end FactorCounting.Gen
