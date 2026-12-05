import FactorCounting.NT.BrunUpper
import FactorCounting.DensityAll
import FactorCounting.EffectiveQPCor

/-!
# The D-eff2 rate (notes/04 §32.5, notes/05 §17): `occ_N(v) ≪_v N (log log N)^{v-1} / log N`

Part 1 (counting integers with few small prime factors). `z = 2^m`, `P = primesUpTo m`.
* `smPart z x`: the `z`-smooth part `∏_{p ≤ z} p^{v_p(x)}`; `x / smPart` has no prime factor `≤ z`.
* `fewP N z B = #{x ∈ [1,N] : at most B primes ≤ z divide x}`.
* `fewP_le`: `#fewP ≤ Σ_{s ∈ Ssm} #rough(N/s)` (`Ssm`: `z`-smooth `s ≤ N` with `≤ B` prime factors).
* `smooth_card`: `#smoothIn S X ≤ (log₂ X + 1)^{|S|}`.
* `recip_Ssm`: `Σ_{s ∈ Ssm} 1/s ≤ e σ^B`, `σ = Σ_{p ∈ P} 1/(p-1) ≥ 1` (Rankin with `y = σ`).
* `card_Ssm`: `#Ssm ≤ (2^m + 1)^B (log₂ N + 1)^B`.
Part 3: `few_bound` (`#fewP ≤ N (1/(m log 2) + tail) e σ^B + (2^m+1)^{B+ρ} (log₂ N + 1)^B`), `sig_le`, `fewSet_le`.
Part 4: `tail_ok`, `seen` (all of `[2, 2^m]` has occurred by `2^(L/2) + 4`, via
`QP.first_occurrence_quasipoly`), `rest_le`, and
* `occ_rate` (**D-eff2, machine-checked**): for `v ≥ 4` and `log₂ log₂ N ≥ 40·2^33 + v + 2`,
  `occ_N(v) ≤ (4·10^6 e 17^{v-3}/log 2 + 1) · N (log₂ log₂ N + 1)^{v-1} / log₂ N`.
  Parameters: `L = log₂ N`, `λ = log₂ L`, `z = 2^m` with `m = ⌊L / (10^6 (λ+1)²)⌋`, sieve level
  `ρ = 2(25 + 13(log₂ m + 1))`; inputs `DensityAll.occ_le_few` (notes/07) and `NT.brun_upper`.
-/

namespace FactorCounting.Rate

open Finset NT

/-- The `z`-smooth part of `x`. -/
def smPart (z x : ℕ) : ℕ := (x.factorization.filter (· ≤ z)).prod (· ^ ·)

lemma filter_le_fact (z x : ℕ) : x.factorization.filter (· ≤ z) ≤ x.factorization := by
  intro p; rw [Finsupp.filter_apply]; split_ifs <;> simp

lemma smPart_dvd (z x : ℕ) : smPart z x ∣ x :=
  Nat.prod_pow_dvd_of_le_factorization (filter_le_fact z x)

lemma smPart_fact (z x : ℕ) : (smPart z x).factorization = x.factorization.filter (· ≤ z) :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (filter_le_fact z x)

lemma smPart_pos {z x : ℕ} (hx : x ≠ 0) : 0 < smPart z x :=
  Nat.pos_of_ne_zero fun h => hx (Nat.eq_zero_of_zero_dvd (h ▸ smPart_dvd z x))

lemma smPart_primeFactors {z x : ℕ} (hx : x ≠ 0) :
    (smPart z x).primeFactors = x.primeFactors.filter (· ≤ z) := by
  ext p
  rw [← Nat.support_factorization, smPart_fact, Finsupp.support_filter, Nat.support_factorization]

lemma rough_of_div {z x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hpz : p ≤ z) :
    ¬ p ∣ x / smPart z x := by
  intro hd
  have hq0 : x / smPart z x ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (smPart_dvd z x)) (smPart_pos hx)
    omega
  have h1 : 1 ≤ (x / smPart z x).factorization p :=
    (hp.dvd_iff_one_le_factorization hq0).mp hd
  rw [Nat.factorization_div (smPart_dvd z x), smPart_fact, Finsupp.tsub_apply,
    Finsupp.filter_apply_pos (f := x.factorization) (p := fun y => y ≤ z) hpz] at h1
  omega

/-- Integers in `[1, N]` with at most `B` prime factors `≤ z`. -/
def fewP (N z B : ℕ) : Finset ℕ := (Icc 1 N).filter (fun x => (x.primeFactors.filter (· ≤ z)).card ≤ B)

/-- `z`-smooth `s ≤ N` with at most `B` prime factors. -/
def Ssm (N z B : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun s => (∀ p ∈ s.primeFactors, p ≤ z) ∧ s.primeFactors.card ≤ B)

/-- **Decomposition.** -/
theorem fewP_le (N m B : ℕ) :
    (fewP N (2 ^ m) B).card ≤ ∑ s ∈ Ssm N (2 ^ m) B, (roughSet m 0 (N / s)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := smPart (2 ^ m)) (t := Ssm N (2 ^ m) B)]
  · apply sum_le_sum
    intro s hs
    simp only [Ssm, mem_filter, mem_Icc] at hs
    refine card_le_card_of_injOn (fun x => x / s) (fun x hx => ?_) (fun a ha b hb hab => ?_)
    · obtain ⟨hx1, hsx⟩ := mem_filter.mp hx
      obtain ⟨hx2, -⟩ := mem_filter.mp hx1
      obtain ⟨h1, h2⟩ := mem_Icc.mp hx2
      have hx0 : x ≠ 0 := by omega
      have hdvd : s ∣ x := hsx ▸ smPart_dvd _ x
      unfold roughSet
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega),
        by rw [zero_add]; exact Nat.div_le_div_right h2⟩, ?_⟩
      intro p hp
      rw [← hsx]
      exact rough_of_div hx0 (mem_primesUpTo.mp hp).2 (mem_primesUpTo.mp hp).1
    · have ha' := mem_filter.mp (mem_coe.mp ha)
      have hb' := mem_filter.mp (mem_coe.mp hb)
      have hda : s ∣ a := ha'.2 ▸ smPart_dvd _ a
      have hdb : s ∣ b := hb'.2 ▸ smPart_dvd _ b
      simp only at hab
      rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
  · intro x hx
    simp only [fewP, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
    have hx0 : x ≠ 0 := by omega
    simp only [Ssm, coe_filter, mem_Icc, Set.mem_ofPred_eq]
    refine ⟨⟨smPart_pos hx0, (Nat.le_of_dvd (by omega) (smPart_dvd _ x)).trans hx.1.2⟩, ?_, ?_⟩
    · intro p hp; rw [smPart_primeFactors hx0] at hp; exact (mem_filter.mp hp).2
    · rw [smPart_primeFactors hx0]; exact hx.2

/-- `#smoothIn S X ≤ (log₂ X + 1)^{|S|}`. -/
theorem smooth_card (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (X : ℕ) :
    (smoothIn S X).card ≤ (Nat.log 2 X + 1) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing X with
  | empty =>
    simp only [card_empty, pow_zero]
    refine (card_le_card (s := smoothIn ∅ X) (t := {1}) ?_).trans (by simp)
    intro n hn
    simp only [smoothIn, mem_filter, mem_Icc, notMem_empty] at hn
    simp only [mem_singleton]
    by_contra h
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (show 1 < n by omega)
    exact hn.2 p hp
  | insert q S hqS ih =>
    have hq : q.Prime := hS q (mem_insert_self _ _)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hmaps : ∀ n ∈ smoothIn (insert q S) X,
        (n.factorization q, n / q ^ n.factorization q) ∈ range (Nat.log 2 X + 1) ×ˢ smoothIn S X := by
      intro n hn
      simp only [smoothIn, mem_filter, mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
      have hpos : 0 < n / q ^ n.factorization q :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hq.pos _)
      simp only [mem_product, mem_range, smoothIn, mem_filter, mem_Icc]
      refine ⟨?_, ⟨hpos, (Nat.div_le_self _ _).trans hn.1.2⟩, ?_⟩
      · have h1 : 2 ^ n.factorization q ≤ q ^ n.factorization q :=
          Nat.pow_le_pow_left hq.two_le _
        have h2 : q ^ n.factorization q ≤ X := (Nat.le_of_dvd (by omega) hdvd).trans hn.1.2
        have : n.factorization q ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (h1.trans h2)
        omega
      · intro p hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpn : p ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Nat.div_dvd_of_dvd hdvd), hn0⟩
        rcases mem_insert.mp (hn.2 p hpn) with rfl | h
        · exact absurd hpd (Nat.not_dvd_ordCompl hpp hn0)
        · exact h
    have hinj : Set.InjOn (fun n => (n.factorization q, n / q ^ n.factorization q))
        (smoothIn (insert q S) X) := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      rw [← Nat.ordProj_mul_ordCompl_eq_self a q, ← Nat.ordProj_mul_ordCompl_eq_self b q, hab.2, hab.1]
    have := card_le_card_of_injOn _ hmaps hinj
    rw [card_product, card_range] at this
    rw [card_insert_of_notMem hqS, pow_succ]
    calc (smoothIn (insert q S) X).card ≤ (Nat.log 2 X + 1) * (smoothIn S X).card := this
      _ ≤ (Nat.log 2 X + 1) * (Nat.log 2 X + 1) ^ S.card := Nat.mul_le_mul_left _ (ih hS' X)
      _ = (Nat.log 2 X + 1) ^ S.card * (Nat.log 2 X + 1) := by ring

/-- `σ = Σ_{p ≤ 2^m} 1/(p-1)`. -/
noncomputable def sig (m : ℕ) : ℝ := ∑ p ∈ primesUpTo m, 1 / ((p : ℝ) - 1)

lemma two_mem {m : ℕ} (hm : 1 ≤ m) : 2 ∈ primesUpTo m :=
  mem_primesUpTo.mpr ⟨le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm), Nat.prime_two⟩

lemma pm1_pos {m p : ℕ} (hp : p ∈ primesUpTo m) : (0 : ℝ) < (p : ℝ) - 1 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesUpTo.mp hp).2.two_le
  linarith

lemma sig_ge {m : ℕ} (hm : 1 ≤ m) : 1 ≤ sig m := by
  unfold sig
  have h := single_le_sum (f := fun p : ℕ => 1 / ((p : ℝ) - 1)) (fun p hp => (one_div_pos.mpr (pm1_pos hp)).le)
    (two_mem hm)
  norm_num at h ⊢; linarith

lemma dvd_of_pf {s : ℕ} {S : Finset ℕ} (hpf : s.primeFactors = S) : (∏ p ∈ S, p) ∣ s :=
  hpf ▸ Nat.prod_primeFactors_dvd s

/-- Fibre bound: smooth `s ≤ N` with prime-factor set exactly `S`. -/
lemma fibre_recip (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hpos : ∀ p ∈ S, (0 : ℝ) < (p : ℝ) - 1) :
    ∑ s ∈ (Icc 1 N).filter (fun s => s.primeFactors = S), (1 : ℝ) / s ≤ ∏ p ∈ S, (1 / ((p : ℝ) - 1)) := by
  classical
  set D := ∏ p ∈ S, p
  have hDpos : 0 < D := prod_pos fun p hp => (hS p hp).pos
  have hmaps : ∀ s ∈ (Icc 1 N).filter (fun s => s.primeFactors = S), s / D ∈ smoothIn S N := by
    intro s hs
    obtain ⟨hs1, hpf⟩ := mem_filter.mp hs
    obtain ⟨h1, h2⟩ := mem_Icc.mp hs1
    have hdvd : D ∣ s := dvd_of_pf hpf
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hDpos,
      (Nat.div_le_self _ _).trans h2⟩, fun p hp => ?_⟩
    rw [← hpf]
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) (by omega) hp
  have hinj : Set.InjOn (fun s => s / D) ((Icc 1 N).filter (fun s => s.primeFactors = S)) := by
    intro a ha b hb hab
    have hda : D ∣ a := dvd_of_pf (mem_filter.mp (mem_coe.mp ha)).2
    have hdb : D ∣ b := dvd_of_pf (mem_filter.mp (mem_coe.mp hb)).2
    simp only at hab
    rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
  have hval : ∀ s ∈ (Icc 1 N).filter (fun s => s.primeFactors = S), (1 : ℝ) / s =
      (1 / (D : ℝ)) * (1 / ((s / D : ℕ) : ℝ)) := by
    intro s hs
    have hdvd : D ∣ s := dvd_of_pf (mem_filter.mp hs).2
    have : (s : ℝ) = (D : ℝ) * ((s / D : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [this, one_div_mul_one_div]
  calc ∑ s ∈ (Icc 1 N).filter (fun s => s.primeFactors = S), (1 : ℝ) / s
      = ∑ s ∈ (Icc 1 N).filter (fun s => s.primeFactors = S), (1 / (D : ℝ)) * (1 / ((s / D : ℕ) : ℝ)) :=
        sum_congr rfl hval
    _ = (1 / (D : ℝ)) * ∑ n ∈ ((Icc 1 N).filter (fun s => s.primeFactors = S)).image (fun s => s / D),
          (1 / ((n : ℕ) : ℝ)) := by
        rw [mul_sum, sum_image hinj]
    _ ≤ (1 / (D : ℝ)) * ∑ n ∈ smoothIn S N, (1 : ℝ) / n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn; obtain ⟨s, hs, rfl⟩ := mem_image.mp hn; exact hmaps s hs
        · intro _ _ _; positivity
    _ ≤ (1 / (D : ℝ)) * ∏ p ∈ S, ((p : ℝ) / (p - 1)) :=
        mul_le_mul_of_nonneg_left (smooth_recip_le S hS N) (by positivity)
    _ = ∏ p ∈ S, (1 / ((p : ℝ) - 1)) := by
        simp only [D]; push_cast
        rw [one_div, ← prod_inv_distrib, ← prod_mul_distrib]
        apply prod_congr rfl; intro p hp
        have := hpos p hp
        have : (p : ℝ) ≠ 0 := by linarith
        field_simp

/-- **Reciprocal sum over `Ssm`.** -/
theorem recip_Ssm {m : ℕ} (hm : 1 ≤ m) (N B : ℕ) :
    ∑ s ∈ Ssm N (2 ^ m) B, (1 : ℝ) / s ≤ Real.exp 1 * sig m ^ B := by
  classical
  set P := primesUpTo m
  set σ := sig m
  have hσ := sig_ge hm
  set T := P.powerset.filter (fun S => S.card ≤ B)
  -- fibre by prime-factor set
  have hmaps : ∀ s ∈ Ssm N (2 ^ m) B, s.primeFactors ∈ T := by
    intro s hs
    obtain ⟨-, hz, hB⟩ := (by simpa [Ssm] using hs : (1 ≤ s ∧ s ≤ N) ∧ (∀ p ∈ s.primeFactors, p ≤ 2 ^ m) ∧
      s.primeFactors.card ≤ B)
    refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => mem_primesUpTo.mpr ⟨hz p hp,
      Nat.prime_of_mem_primeFactors hp⟩, hB⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ S ∈ T, ∑ s ∈ (Ssm N (2 ^ m) B).filter (fun s => s.primeFactors = S), (1 : ℝ) / s ≤
      ∏ p ∈ S, (1 / ((p : ℝ) - 1)) := by
    intro S hS
    have hSP : S ⊆ P := mem_powerset.mp (mem_filter.mp hS).1
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (fibre_recip N S (fun p hp => (mem_primesUpTo.mp (hSP hp)).2) (fun p hp => pm1_pos (hSP hp)))
    intro s hs
    obtain ⟨hs1, hpf⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs1).1, hpf⟩
  refine (sum_le_sum hfib).trans ?_
  -- Rankin with y = σ
  have hR : ∀ S ∈ T, ∏ p ∈ S, (1 / ((p : ℝ) - 1)) ≤ σ ^ B * ∏ p ∈ S, (1 / ((p : ℝ) - 1) / σ) := by
    intro S hS
    have hSB := (mem_filter.mp hS).2
    have hSP : S ⊆ P := mem_powerset.mp (mem_filter.mp hS).1
    have e2 : ∏ p ∈ S, (1 / ((p : ℝ) - 1) / σ) = (∏ p ∈ S, (1 / ((p : ℝ) - 1))) / σ ^ S.card := by
      rw [prod_div_distrib, prod_const]
    rw [e2]
    have hσpos : 0 < σ := by linarith
    have h1 : σ ^ S.card ≤ σ ^ B := pow_le_pow_right₀ hσ hSB
    have hprod : 0 ≤ ∏ p ∈ S, (1 / ((p : ℝ) - 1)) :=
      prod_nonneg fun p hp => (one_div_pos.mpr (pm1_pos (hSP hp))).le
    have hk : 0 < σ ^ S.card := by positivity
    have e : ∏ p ∈ S, (1 / ((p : ℝ) - 1)) = σ ^ S.card * ((∏ p ∈ S, (1 / ((p : ℝ) - 1))) / σ ^ S.card) := by
      field_simp
    calc ∏ p ∈ S, (1 / ((p : ℝ) - 1)) = σ ^ S.card * ((∏ p ∈ S, (1 / ((p : ℝ) - 1))) / σ ^ S.card) := e
      _ ≤ σ ^ B * ((∏ p ∈ S, (1 / ((p : ℝ) - 1))) / σ ^ S.card) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  refine (sum_le_sum hR).trans ?_
  rw [← mul_sum]
  have hall : ∑ S ∈ T, ∏ p ∈ S, (1 / ((p : ℝ) - 1) / σ) ≤ ∏ p ∈ P, (1 / ((p : ℝ) - 1) / σ + 1) := by
    rw [prod_add]
    simp only [prod_const_one, mul_one]
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro S hS _
    exact prod_nonneg fun p hp => by
      have := pm1_pos (mem_powerset.mp hS hp); have : 0 < σ := by linarith
      positivity
  have hexp : ∏ p ∈ P, (1 / ((p : ℝ) - 1) / σ + 1) ≤ Real.exp 1 := by
    calc ∏ p ∈ P, (1 / ((p : ℝ) - 1) / σ + 1) ≤ ∏ p ∈ P, Real.exp (1 / ((p : ℝ) - 1) / σ) := by
          apply prod_le_prod
          · intro p hp; have := pm1_pos hp; have : 0 < σ := by linarith
            positivity
          · intro p _; linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1) / σ)]
      _ = Real.exp (∑ p ∈ P, 1 / ((p : ℝ) - 1) / σ) := (Real.exp_sum _ _).symm
      _ = Real.exp 1 := by
          congr 1
          rw [← sum_div]
          have : 0 < σ := by linarith
          exact div_self this.ne'
  have hσB : 0 ≤ σ ^ B := by positivity
  calc σ ^ B * ∑ S ∈ T, ∏ p ∈ S, (1 / ((p : ℝ) - 1) / σ) ≤ σ ^ B * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (hall.trans hexp) hσB
    _ = Real.exp 1 * σ ^ B := by ring

/-- **Cardinality of `Ssm`.** -/
theorem card_Ssm (m N B : ℕ) :
    ((Ssm N (2 ^ m) B).card : ℝ) ≤ ((2 : ℝ) ^ m + 1) ^ B * ((Nat.log 2 N : ℝ) + 1) ^ B := by
  classical
  set P := primesUpTo m
  set T := P.powerset.filter (fun S => S.card ≤ B)
  have hmaps : ∀ s ∈ Ssm N (2 ^ m) B, s.primeFactors ∈ T := by
    intro s hs
    obtain ⟨-, hz, hB⟩ := (by simpa [Ssm] using hs : (1 ≤ s ∧ s ≤ N) ∧ (∀ p ∈ s.primeFactors, p ≤ 2 ^ m) ∧
      s.primeFactors.card ≤ B)
    refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => mem_primesUpTo.mpr ⟨hz p hp,
      Nat.prime_of_mem_primeFactors hp⟩, hB⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ T, ((Ssm N (2 ^ m) B).filter (fun s => s.primeFactors = S)).card ≤
      (Nat.log 2 N + 1) ^ B := by
    intro S hS
    have hSP : S ⊆ P := mem_powerset.mp (mem_filter.mp hS).1
    have hSB := (mem_filter.mp hS).2
    refine (card_le_card ?_).trans ((smooth_card S (fun p hp => (mem_primesUpTo.mp (hSP hp)).2) N).trans
      (Nat.pow_le_pow_right (by omega) hSB))
    intro s hs
    obtain ⟨hs1, hpf⟩ := mem_filter.mp hs
    obtain ⟨hs2, -⟩ := mem_filter.mp hs1
    exact mem_filter.mpr ⟨hs2, fun p hp => hpf ▸ hp⟩
  have h1 := sum_le_sum hfib
  rw [sum_const, smul_eq_mul] at h1
  have hT : (T.card : ℝ) ≤ ((P.card : ℝ) + 1) ^ B := trunc_card m B
  have hPc : ((P.card : ℝ) + 1) ^ B ≤ ((2 : ℝ) ^ m + 1) ^ B := by
    apply pow_le_pow_left₀ (by positivity)
    have : (P.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast primesUpTo_card m
    linarith
  have h1R : (∑ S ∈ T, ((Ssm N (2 ^ m) B).filter (fun s => s.primeFactors = S)).card : ℝ) ≤
      T.card * ((Nat.log 2 N : ℝ) + 1) ^ B := by exact_mod_cast h1
  push_cast
  calc (∑ S ∈ T, ((Ssm N (2 ^ m) B).filter (fun s => s.primeFactors = S)).card : ℝ)
      ≤ T.card * ((Nat.log 2 N : ℝ) + 1) ^ B := h1R
    _ ≤ ((2 : ℝ) ^ m + 1) ^ B * ((Nat.log 2 N : ℝ) + 1) ^ B :=
        mul_le_mul_of_nonneg_right (hT.trans hPc) (by positivity)

/-! ## Part 3: the count of integers with few small prime factors -/

/-- **Few small prime factors.** -/
theorem few_bound {m ρ : ℕ} (hm : 1 ≤ m) (hρ : Even ρ) (N B : ℕ) :
    ((fewP N (2 ^ m) B).card : ℝ) ≤
      N * (1 / ((m : ℝ) * Real.log 2) + (2 / 3) ^ (ρ + 1) * Bm m) * (Real.exp 1 * sig m ^ B) +
      ((2 : ℝ) ^ m + 1) ^ B * ((Nat.log 2 N : ℝ) + 1) ^ B * ((2 : ℝ) ^ m + 1) ^ ρ := by
  classical
  set c := 1 / ((m : ℝ) * Real.log 2) + (2 / 3) ^ (ρ + 1) * Bm m
  set R := ((2 : ℝ) ^ m + 1) ^ ρ
  have hc0 : 0 ≤ c := by
    have : 0 < (m : ℝ) * Real.log 2 := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have := Bm_pos hm; positivity
  have h1 : ((fewP N (2 ^ m) B).card : ℝ) ≤ ∑ s ∈ Ssm N (2 ^ m) B, ((roughSet m 0 (N / s)).card : ℝ) := by
    exact_mod_cast fewP_le N m B
  have h2 : ∀ s ∈ Ssm N (2 ^ m) B, ((roughSet m 0 (N / s)).card : ℝ) ≤ N * c * (1 / (s : ℝ)) + R := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.mp (mem_filter.mp hs).1).1
    have hb := brun_upper (m := m) (r := ρ) hm hρ 0 (N / s)
    have hdiv : ((N / s : ℕ) : ℝ) ≤ N * (1 / (s : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hs1)]
      exact_mod_cast Nat.div_mul_le_self N s
    calc ((roughSet m 0 (N / s)).card : ℝ) ≤ ((N / s : ℕ) : ℝ) * c + R := hb
      _ ≤ N * (1 / (s : ℝ)) * c + R := by gcongr
      _ = N * c * (1 / (s : ℝ)) + R := by ring
  have h3 := sum_le_sum h2
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h3
  have hrec := recip_Ssm hm N B
  have hcard := card_Ssm m N B
  have hNc : 0 ≤ (N : ℝ) * c := by positivity
  have hR0 : 0 ≤ R := by positivity
  calc ((fewP N (2 ^ m) B).card : ℝ) ≤ N * c * ∑ s ∈ Ssm N (2 ^ m) B, (1 : ℝ) / s +
        ((Ssm N (2 ^ m) B).card : ℝ) * R := h1.trans h3
    _ ≤ N * c * (Real.exp 1 * sig m ^ B) +
        ((2 : ℝ) ^ m + 1) ^ B * ((Nat.log 2 N : ℝ) + 1) ^ B * R := by
        gcongr

/-- `σ ≤ 9 + 8 log m`. -/
lemma sig_le {m : ℕ} (hm : 1 ≤ m) : sig m ≤ 9 + 8 * Real.log m := by
  classical
  have hsplit : primesUpTo m = insert 2 (oddPrimes m) := by
    ext p
    simp only [primesUpTo, oddPrimes, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp2 : p = 2
      · left; exact hp2
      · right; exact ⟨⟨by have := h2.two_le; omega, by omega⟩, h2⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                  have : 2 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
                  omega, Nat.prime_two⟩
      · exact ⟨by omega, h3⟩
  have h2n : (2 : ℕ) ∉ oddPrimes m := by simp [oddPrimes]
  unfold sig
  rw [hsplit, sum_insert h2n]
  have hodd : ∑ p ∈ oddPrimes m, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ oddPrimes m, 2 * (1 / (p : ℝ)) := by
    apply sum_le_sum; intro p hp
    have h3 : (3 : ℝ) ≤ p := by
      have := (mem_filter.mp hp).1; simp only [mem_Ioc] at this; exact_mod_cast this.1
    rw [div_le_iff₀ (by linarith)]
    field_simp
    linarith
  rw [← mul_sum] at hodd
  have hr := recip_sum_le m
  have hh := harmonic_le_one_add_log m
  have h2 : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
  rw [h2]
  have : (harmonic m : ℝ) ≤ 1 + Real.log m := by exact_mod_cast hh
  linarith

/-- `fewSet` (divisors in `[2, z]`) is contained in `fewP` (prime factors `≤ z`), up to `0`. -/
lemma fewSet_le (N z k : ℕ) : (fewSet N z k).card ≤ (fewP N z k).card + 1 := by
  classical
  have hsub : fewSet N z k ⊆ insert 0 (fewP N z k) := by
    intro x hx
    simp only [fewSet, mem_filter, mem_range] at hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hx0, by omega⟩, le_trans (card_le_card ?_) hx.2⟩
    intro p hp
    obtain ⟨hpf, hpz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).two_le, hpz⟩,
      Nat.dvd_of_mem_primeFactors hpf⟩
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-! ## Part 4: the rate -/

lemma Bm_le (m : ℕ) : Bm m ≤ 2 ^ (20 + 12 * (Nat.log 2 m + 1)) := by
  unfold Bm
  have hm : ((m : ℕ) : ℝ) ^ 12 ≤ (2 : ℝ) ^ (12 * (Nat.log 2 m + 1)) := by
    rw [pow_mul']
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) m).le
  have he := QP.exp12_le
  calc 4 * Real.exp 12 * ((m : ℕ) : ℝ) ^ 12 ≤ 4 * 2 ^ 18 * (2 : ℝ) ^ (12 * (Nat.log 2 m + 1)) := by
        gcongr
    _ = 2 ^ (20 + 12 * (Nat.log 2 m + 1)) := by rw [pow_add]; ring

/-- The truncation level. -/
def rhoOf (m : ℕ) : ℕ := 2 * (25 + 13 * (Nat.log 2 m + 1))

lemma rho_even (m : ℕ) : Even (rhoOf m) := ⟨25 + 13 * (Nat.log 2 m + 1), by unfold rhoOf; ring⟩

/-- The Rankin tail is below the main term. -/
lemma tail_ok {m : ℕ} (hm : 1 ≤ m) :
    (2 / 3 : ℝ) ^ (rhoOf m + 1) * Bm m ≤ 1 / ((m : ℝ) * Real.log 2) := by
  set k := Nat.log 2 m + 1
  have h1 : (2 / 3 : ℝ) ^ (rhoOf m + 1) ≤ (1 / 2) ^ (25 + 13 * k) := by
    calc (2 / 3 : ℝ) ^ (rhoOf m + 1) ≤ (2 / 3) ^ (rhoOf m) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = ((2 / 3 : ℝ) ^ 2) ^ (25 + 13 * k) := by rw [← pow_mul]; rfl
      _ ≤ (1 / 2) ^ (25 + 13 * k) := pow_le_pow_left₀ (by positivity) (by norm_num) _
  have h2 := Bm_le m
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmk : (m : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB0 := (Bm_pos hm).le
  have key : (1 / 2 : ℝ) ^ (25 + 13 * k) * 2 ^ (20 + 12 * k) = 1 / 2 ^ (5 + k) := by
    rw [one_div_pow, show 25 + 13 * k = (5 + k) + (20 + 12 * k) by ring, pow_add]
    field_simp
  calc (2 / 3 : ℝ) ^ (rhoOf m + 1) * Bm m ≤ (1 / 2) ^ (25 + 13 * k) * 2 ^ (20 + 12 * k) := by
        apply mul_le_mul h1 h2 hB0 (by positivity)
    _ = 1 / 2 ^ (5 + k) := key
    _ ≤ 1 / ((m : ℝ) * Real.log 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (m : ℝ) * Real.log 2 ≤ 2 ^ k := by nlinarith
        calc (m : ℝ) * Real.log 2 ≤ 2 ^ k := this
          _ ≤ 2 ^ (5 + k) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma two_pow_mono {e k : ℕ} (h : e ≤ k) : 2 ^ e ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h

/-- **All of `[2, 2^m]` has occurred by time `2^(L/2) + 4`** (from `first_occurrence_quasipoly`). -/
lemma seen {L lam m : ℕ} (hL : 2 ^ lam ≤ L) (hlamL : Nat.log 2 L = lam) (hlam0 : 40 * 2 ^ 33 + 2 ≤ lam)
    (hpoly : 10 ^ 8 * (lam + 1) ^ 4 ≤ L) (hm : 10 ^ 6 * ((lam + 1) ^ 2 * m) ≤ L) :
    ∀ w, 2 ≤ w → w ≤ 2 ^ m → ∃ j ≤ 2 ^ (L / 2) + 4, F j = w := by
  intro w hw1 hw2
  have hM : Nat.log 2 (2 ^ (L / 2)) = L / 2 := Nat.log_pow (by norm_num) _
  -- 2^(lam-1) ≤ L/2
  have hhalf : 2 ^ (lam - 1) ≤ L / 2 := by
    have : 2 ^ lam = 2 * 2 ^ (lam - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hE : 2 ^ 1626 + 400 ≤ L / 2 := by
    have h1 : 2 ^ 1627 ≤ 2 ^ (lam - 1) := two_pow_mono (by omega)
    have h2 : (2 : ℕ) ^ 1627 = 2 * 2 ^ 1626 := by rw [pow_succ]; ring
    have h3 : 400 ≤ 2 ^ 1626 := le_trans (by norm_num : 400 ≤ 2 ^ 9) (two_pow_mono (by norm_num))
    have h1' : 2 * 2 ^ 1626 ≤ 2 ^ (lam - 1) := h2 ▸ h1
    clear h1 h2
    generalize (2 : ℕ) ^ 1626 = X at h1' h3 ⊢
    omega
  have hlamM : 40 * 2 ^ 33 ≤ Nat.log 2 (Nat.log 2 (2 ^ (L / 2))) := by
    rw [hM]
    have : lam - 1 ≤ Nat.log 2 (L / 2) := Nat.le_log_of_pow_le (by norm_num) hhalf
    omega
  have ha : Nat.log 2 (L / 2) ≤ lam := by
    rw [← hlamL]; exact Nat.log_mono_right (Nat.div_le_self _ _)
  have hb : Nat.log 2 w ≤ m := by
    have := Nat.log_mono_right (b := 2) hw2
    rwa [Nat.log_pow (by norm_num)] at this
  have hkM : 200000 * (Nat.log 2 (Nat.log 2 (2 ^ (L / 2))) + 1) ^ 2 *
      (Nat.log 2 w + 37 + 12 * Nat.log 2 (Nat.log 2 (2 ^ (L / 2)))) ≤ Nat.log 2 (2 ^ (L / 2)) := by
    rw [hM]
    set a := Nat.log 2 (L / 2)
    set b := Nat.log 2 w
    have h1 : (a + 1) ^ 2 ≤ (lam + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : b + 37 + 12 * a ≤ m + 37 + 12 * lam := by omega
    have h3 : (a + 1) ^ 2 * (b + 37 + 12 * a) ≤ (lam + 1) ^ 2 * (m + 37 + 12 * lam) := Nat.mul_le_mul h1 h2
    have h4 : (lam + 1) ^ 2 * (37 + 12 * lam) ≤ 49 * (lam + 1) ^ 4 := by
      have : 37 + 12 * lam ≤ 49 * (lam + 1) ^ 2 := by nlinarith
      calc (lam + 1) ^ 2 * (37 + 12 * lam) ≤ (lam + 1) ^ 2 * (49 * (lam + 1) ^ 2) := Nat.mul_le_mul_left _ this
        _ = 49 * (lam + 1) ^ 4 := by ring
    have e : (lam + 1) ^ 2 * (m + 37 + 12 * lam) = (lam + 1) ^ 2 * m + (lam + 1) ^ 2 * (37 + 12 * lam) := by ring
    have h5 : 200000 * (a + 1) ^ 2 * (b + 37 + 12 * a) = 200000 * ((a + 1) ^ 2 * (b + 37 + 12 * a)) := by ring
    rw [h5]
    omega
  obtain ⟨n, hn, hF⟩ := QP.first_occurrence_quasipoly (2 ^ (L / 2)) (two_pow_mono hE) hlamM w (by omega) hkM
  exact ⟨n, hn, hF⟩

lemma rho_le {m lam : ℕ} (h : Nat.log 2 m ≤ lam) : rhoOf m ≤ 76 * (lam + 1) := by unfold rhoOf; omega

/-- **The lower-order terms are `≤ N / log₂ N`.** -/
lemma rest_le {N L lam m B : ℕ} (hLN : Nat.log 2 N = L) (hN : N ≠ 0) (hlamL : Nat.log 2 L = lam)
    (hlam : 64 ≤ lam) (hpoly : 10 ^ 8 * (lam + 1) ^ 4 ≤ L) (hm : 10 ^ 6 * ((lam + 1) ^ 2 * m) ≤ L)
    (hB : B ≤ lam + 1) :
    (2 ^ (L / 2) + 4 + 3 + 2 ^ m + 1 + (2 ^ m + 1) ^ B * (L + 1) ^ B * (2 ^ m + 1) ^ (rhoOf m)) * L ≤ N := by
  have h2L : 2 ^ L ≤ N := hLN ▸ Nat.pow_log_le_self 2 hN
  have hL0 : L ≠ 0 := by
    intro h; rw [h] at hlamL; simp at hlamL; omega
  have hLlt : L < 2 ^ (lam + 1) := hlamL ▸ Nat.lt_pow_succ_log_self (by norm_num) L
  have hLpow : 2 ^ lam ≤ L := hlamL ▸ Nat.pow_log_le_self 2 hL0
  have hL1000 : 1000 ≤ L := le_trans (le_trans (by norm_num : 1000 ≤ 2 ^ 64) (two_pow_mono hlam)) hLpow
  have hl1 : 1 ≤ (lam + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hmL : m ≤ L := by
    have : m ≤ (lam + 1) ^ 2 * m := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hlogm : Nat.log 2 m ≤ lam := hlamL ▸ Nat.log_mono_right hmL
  have hρ := rho_le hlogm
  -- the big term
  have hbase : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have hL1 : L + 1 ≤ 2 ^ (lam + 1) := hLlt
  have hbig : (2 ^ m + 1) ^ B * (L + 1) ^ B * (2 ^ m + 1) ^ (rhoOf m) ≤
      2 ^ ((m + 1) * B + (lam + 1) * B + (m + 1) * rhoOf m) := by
    rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    apply Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.pow_le_pow_left hL1 _))
      (Nat.pow_le_pow_left hbase _)
  -- exponent ≤ L/8
  have hE : (m + 1) * B + (lam + 1) * B + (m + 1) * rhoOf m ≤ L / 8 := by
    have e1 : (m + 1) * B + (m + 1) * rhoOf m ≤ (m + 1) * (77 * (lam + 1)) := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have e2 : (lam + 1) * B ≤ (lam + 1) * (lam + 1) := Nat.mul_le_mul_left _ hB
    have e3 : (lam + 1) * m ≤ (lam + 1) ^ 2 * m := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
    have e4 : (lam + 1) * (lam + 1) ≤ (lam + 1) ^ 4 := by
      rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    have e5 : (lam + 1) ≤ (lam + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    have e6 : (m + 1) * (77 * (lam + 1)) = 77 * ((lam + 1) * m) + 77 * (lam + 1) := by ring
    omega
  have hm8 : m ≤ L / 8 := by
    have : (lam + 1) ^ 2 * m ≥ m := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hp1 : 2 ^ ((m + 1) * B + (lam + 1) * B + (m + 1) * rhoOf m) ≤ 2 ^ (L / 2) := two_pow_mono (by omega)
  have hp2 : 2 ^ m ≤ 2 ^ (L / 2) := two_pow_mono (by omega)
  have hp3 : 8 ≤ 2 ^ (L / 2) := le_trans (by norm_num : 8 ≤ 2 ^ 3) (two_pow_mono (by omega))
  have hsum : 2 ^ (L / 2) + 4 + 3 + 2 ^ m + 1 + (2 ^ m + 1) ^ B * (L + 1) ^ B * (2 ^ m + 1) ^ (rhoOf m) ≤
      2 ^ (L / 2 + 2) := by
    rw [pow_add]; omega
  -- 2^(L/2+2) · L ≤ 2^L
  set t := L - L / 2 - 2
  have ht : 64 ≤ t := by omega
  have h16 := sixteen_pow_four_le t ht
  have hLt : L ≤ 16 * t ^ 4 := by
    have : t ≤ t ^ 4 := Nat.le_self_pow (by norm_num) t
    omega
  have hsplit : 2 ^ L = 2 ^ (L / 2 + 2) * 2 ^ t := by rw [← pow_add]; congr 1; omega
  calc (2 ^ (L / 2) + 4 + 3 + 2 ^ m + 1 + (2 ^ m + 1) ^ B * (L + 1) ^ B * (2 ^ m + 1) ^ (rhoOf m)) * L
      ≤ 2 ^ (L / 2 + 2) * 2 ^ t := Nat.mul_le_mul hsum (hLt.trans h16)
    _ = 2 ^ L := hsplit.symm
    _ ≤ N := h2L

/-- **The D-eff2 rate, machine-checked.** For every `v ≥ 4` and every `N` with
`log₂ log₂ N ≥ 40·2^33 + v + 2`,
`occ_N(v) ≤ C_v · N · (log₂ log₂ N + 1)^{v-1} / log₂ N`, `C_v = 4·10^6 · e · 17^{v-3} / log 2 + 1`. -/
theorem occ_rate (v : ℕ) (hv : 4 ≤ v) (N : ℕ) (hlam : 40 * 2 ^ 33 + v + 2 ≤ Nat.log 2 (Nat.log 2 N)) :
    (occ N v : ℝ) ≤ (4 * 10 ^ 6 * Real.exp 1 * 17 ^ (v - 3) / Real.log 2 + 1) * N *
      ((Nat.log 2 (Nat.log 2 N) : ℝ) + 1) ^ (v - 1) / Nat.log 2 N := by
  classical
  set L := Nat.log 2 N with hLdef
  set lam := Nat.log 2 L with hlamdef
  set m := L / (10 ^ 6 * (lam + 1) ^ 2) with hmdef
  set B := v - 3 with hBdef
  have hL0 : L ≠ 0 := by intro h; rw [h] at hlamdef; simp at hlamdef; omega
  have hN0 : N ≠ 0 := by intro h; rw [h] at hLdef; simp at hLdef; exact hL0 hLdef
  have hLpow : 2 ^ lam ≤ L := Nat.pow_log_le_self 2 hL0
  have hLlt : L < 2 ^ (lam + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  -- polynomial room
  have hpoly : 10 ^ 8 * (lam + 1) ^ 4 ≤ L := by
    have h1 := poly_le_two_pow (D := 2 ^ 28) (ℓ := lam) (by
      have : max 128 (40 * 2 ^ 28) = 40 * 2 ^ 28 := by norm_num
      rw [this]
      have : 40 * 2 ^ 28 ≤ 40 * 2 ^ 33 := Nat.mul_le_mul_left _ (two_pow_mono (by norm_num))
      omega)
    have h2 : (lam + 1) ^ 4 ≤ (2 * lam) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have e : (2 * lam) ^ 4 = 16 * lam ^ 4 := by ring
    have e2 : (10 : ℕ) ^ 8 * 16 ≤ 20 * 2 ^ 28 := by norm_num
    calc 10 ^ 8 * (lam + 1) ^ 4 ≤ 10 ^ 8 * (16 * lam ^ 4) := by rw [← e]; exact Nat.mul_le_mul_left _ h2
      _ = (10 ^ 8 * 16) * lam ^ 4 := by ring
      _ ≤ (20 * 2 ^ 28) * lam ^ 4 := Nat.mul_le_mul_right _ e2
      _ ≤ 2 ^ lam := h1
      _ ≤ L := hLpow
  have hl1 : 1 ≤ (lam + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hl24 : (lam + 1) ^ 2 ≤ (lam + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm : 10 ^ 6 * ((lam + 1) ^ 2 * m) ≤ L := by
    have := Nat.div_mul_le_self L (10 ^ 6 * (lam + 1) ^ 2)
    calc 10 ^ 6 * ((lam + 1) ^ 2 * m) = m * (10 ^ 6 * (lam + 1) ^ 2) := by ring
      _ ≤ L := this
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) (by positivity)
  have hm2 : L ≤ 2 * (10 ^ 6 * ((lam + 1) ^ 2 * m)) := by
    have h1 := Nat.div_add_mod L (10 ^ 6 * (lam + 1) ^ 2)
    have h2 := Nat.mod_lt L (show 10 ^ 6 * (lam + 1) ^ 2 > 0 by positivity)
    have h3 : 10 ^ 6 * (lam + 1) ^ 2 ≤ 10 ^ 6 * ((lam + 1) ^ 2 * m) := by
      have : (lam + 1) ^ 2 ≤ (lam + 1) ^ 2 * m := Nat.le_mul_of_pos_right _ hm1
      omega
    have e : 10 ^ 6 * (lam + 1) ^ 2 * (L / (10 ^ 6 * (lam + 1) ^ 2)) = 10 ^ 6 * ((lam + 1) ^ 2 * m) := by
      simp only [m]; ring
    omega
  have hB : B ≤ lam + 1 := by omega
  -- occurrences
  have hseen := seen (m := m) hLpow rfl (by omega) hpoly hm
  have hfew := occ_le_few (z := 2 ^ m) (nz := 2 ^ (L / 2) + 4) (v := v) (by omega) hseen N
  have hfs := fewSet_le N (2 ^ m) B
  rw [← hBdef] at hfew
  have hfb := few_bound (m := m) (ρ := rhoOf m) hm1 (rho_even m) N B
  have hrest := rest_le (N := N) (L := L) (lam := lam) (m := m) (B := B) rfl hN0 rfl (by omega) hpoly hm hB
  -- real bookkeeping
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set LL : ℝ := (lam : ℝ) + 1
  have hLL1 : (1 : ℝ) ≤ LL := by simp only [LL]; have : (0 : ℝ) ≤ lam := by positivity
                                 linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  -- c ≤ 2/(m log 2)
  have hc : 1 / ((m : ℝ) * Real.log 2) + (2 / 3) ^ (rhoOf m + 1) * Bm m ≤ 2 / ((m : ℝ) * Real.log 2) := by
    have := tail_ok hm1
    have e : 2 / ((m : ℝ) * Real.log 2) = 1 / ((m : ℝ) * Real.log 2) + 1 / ((m : ℝ) * Real.log 2) := by ring
    linarith
  -- σ ≤ 17 LL
  have hσ : sig m ≤ 17 * LL := by
    have h1 := sig_le hm1
    have hmL : (m : ℝ) < 2 ^ (lam + 1) := by
      have : m ≤ L := by
        have : m ≤ (lam + 1) ^ 2 * m := Nat.le_mul_of_pos_left _ (by omega)
        omega
      exact_mod_cast lt_of_le_of_lt this hLlt
    have h2 : Real.log m < (lam + 1) * Real.log 2 := by
      have := Real.log_lt_log (by linarith) hmL
      rw [Real.log_pow] at this; push_cast at this; exact this
    have h3 : Real.log m ≤ LL := by
      simp only [LL]; push_cast at h2
      have : ((lam : ℝ) + 1) * Real.log 2 ≤ (lam : ℝ) + 1 := by nlinarith
      linarith
    linarith
  have hσ0 : 0 ≤ sig m := by have := sig_ge hm1; linarith
  -- 1/m ≤ 2·10^6 LL²/L
  have hinvm : 1 / (m : ℝ) ≤ 2 * 10 ^ 6 * LL ^ 2 / L := by
    rw [div_le_div_iff₀ (by linarith) hLR]
    have : (L : ℝ) ≤ 2 * (10 ^ 6 * ((lam + 1 : ℕ) ^ 2 * m)) := by exact_mod_cast hm2
    simp only [LL]; push_cast at this ⊢; nlinarith
  -- main term
  set C0 : ℝ := 4 * 10 ^ 6 * Real.exp 1 * 17 ^ B / Real.log 2
  have hNR : (0 : ℝ) ≤ N := by positivity
  have hmain : (N : ℝ) * (1 / ((m : ℝ) * Real.log 2) + (2 / 3) ^ (rhoOf m + 1) * Bm m) *
      (Real.exp 1 * sig m ^ B) ≤ C0 * N * LL ^ (v - 1) / L := by
    have hpowσ : sig m ^ B ≤ (17 * LL) ^ B := pow_le_pow_left₀ hσ0 hσ B
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hcpos : 0 ≤ 1 / ((m : ℝ) * Real.log 2) + (2 / 3) ^ (rhoOf m + 1) * Bm m := by
      have := (Bm_pos hm1).le; positivity
    calc (N : ℝ) * (1 / ((m : ℝ) * Real.log 2) + (2 / 3) ^ (rhoOf m + 1) * Bm m) *
          (Real.exp 1 * sig m ^ B)
        ≤ N * (2 / ((m : ℝ) * Real.log 2)) * (Real.exp 1 * (17 * LL) ^ B) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hc hNR) (mul_le_mul_of_nonneg_left hpowσ he.le)
            (by positivity) (by positivity)
      _ = 2 * Real.exp 1 * 17 ^ B / Real.log 2 * N * LL ^ B * (1 / (m : ℝ)) := by
          rw [mul_pow]; field_simp
      _ ≤ 2 * Real.exp 1 * 17 ^ B / Real.log 2 * N * LL ^ B * (2 * 10 ^ 6 * LL ^ 2 / L) := by
          apply mul_le_mul_of_nonneg_left hinvm (by positivity)
      _ = C0 * N * LL ^ (v - 1) / L := by
          have hv1 : v - 1 = B + 2 := by omega
          rw [hv1, pow_add]; simp only [C0]; field_simp; ring
  -- rest ≤ N / L ≤ N LL^(v-1)/L
  have hrestR : ((2 ^ (L / 2) + 4 + 3 + 2 ^ m + 1 + (2 ^ m + 1) ^ B * (L + 1) ^ B * (2 ^ m + 1) ^ (rhoOf m) : ℕ) : ℝ)
      ≤ N * LL ^ (v - 1) / L := by
    rw [le_div_iff₀ hLR]
    have h1 : ((2 ^ (L / 2) + 4 + 3 + 2 ^ m + 1 + (2 ^ m + 1) ^ B * (L + 1) ^ B * (2 ^ m + 1) ^ (rhoOf m) : ℕ) : ℝ)
        * L ≤ N := by exact_mod_cast hrest
    have h2 : (1 : ℝ) ≤ LL ^ (v - 1) := one_le_pow₀ hLL1
    nlinarith
  -- assemble
  have hocc : (occ N v : ℝ) ≤ ((2 ^ (L / 2) + 4 + 3 : ℕ) : ℝ) + ((2 ^ m : ℕ) : ℝ) + ((fewP N (2 ^ m) B).card : ℝ) + 1 := by
    have : occ N v ≤ (2 ^ (L / 2) + 4 + 3) + 2 ^ m + (fewP N (2 ^ m) B).card + 1 := by omega
    exact_mod_cast this
  have hLcast : ((Nat.log 2 N : ℕ) : ℝ) = (L : ℝ) := rfl
  rw [hLcast] at hfb
  have hbigR : (((2 ^ m + 1) ^ B * (L + 1) ^ B * (2 ^ m + 1) ^ (rhoOf m) : ℕ) : ℝ) =
      ((2 : ℝ) ^ m + 1) ^ B * ((L : ℝ) + 1) ^ B * ((2 : ℝ) ^ m + 1) ^ (rhoOf m) := by push_cast; ring
  have hsplit : ((2 ^ (L / 2) + 4 + 3 + 2 ^ m + 1 + (2 ^ m + 1) ^ B * (L + 1) ^ B * (2 ^ m + 1) ^ (rhoOf m) : ℕ) : ℝ)
      = ((2 ^ (L / 2) + 4 + 3 : ℕ) : ℝ) + ((2 ^ m : ℕ) : ℝ) + 1 +
        ((2 : ℝ) ^ m + 1) ^ B * ((L : ℝ) + 1) ^ B * ((2 : ℝ) ^ m + 1) ^ (rhoOf m) := by
    rw [← hbigR]; push_cast; ring
  have hfinal : (occ N v : ℝ) ≤ C0 * N * LL ^ (v - 1) / L + N * LL ^ (v - 1) / L := by
    linarith
  have hgoal : C0 * N * LL ^ (v - 1) / L + N * LL ^ (v - 1) / L = (C0 + 1) * N * LL ^ (v - 1) / L := by ring
  rw [hgoal] at hfinal
  simpa [C0, B, LL] using hfinal

end FactorCounting.Rate
