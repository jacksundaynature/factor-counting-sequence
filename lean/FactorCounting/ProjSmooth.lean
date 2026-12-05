import FactorCounting.ProjS

/-!
# Arithmetic of `S`-smooth numbers for proj_S

`Smooth S t` : `t ≠ 0` and every prime factor of `t` lies in `S`.
* `gS_dvd`, `gS_le`: the `S`-part divides `x` (so it is `≤ x` for `x ≠ 0`).
* `gS_smooth`, `smooth_of_dvd`, `gS_of_smooth`.
* `gS_dvd_pow_of_free`: if no `p ∈ S` has `p^(k+1) ∣ x` then `gS S x ∣ (∏ S)^k`.
* `recip_sum_le`: for every finite set `E` of `S`-smooth numbers, `∑_{u ∈ E} 1/u ≤ 2^|S|`.
-/

namespace FactorCounting.Gen

/-- `S`-smooth positive integers. -/
def Smooth (S : Finset ℕ) (t : ℕ) : Prop := t ≠ 0 ∧ ∀ p, p.Prime → p ∣ t → p ∈ S

lemma smooth_of_dvd {S : Finset ℕ} {t t' : ℕ} (ht : Smooth S t) (h : t' ∣ t) : Smooth S t' :=
  ⟨fun h0 => ht.1 (Nat.eq_zero_of_zero_dvd (h0 ▸ h)), fun p hp hpt => ht.2 p hp (hpt.trans h)⟩

lemma gS_smooth {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (x : ℕ) : Smooth S (gS S x) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS p hp).ne_zero, fun q hq hqd => ?_⟩
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqd
  have := (Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp (hq.dvd_of_dvd_pow hqp)
  rw [this]; exact hp

lemma gS_of_smooth {S : Finset ℕ} {t : ℕ} (ht : Smooth S t) : gS S t = t := by
  unfold gS
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self ht.1]
  rw [Finsupp.prod_of_support_subset _ (s := S)]
  · intro p hp
    rw [Nat.support_factorization] at hp
    exact ht.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · intro p _; simp

lemma gS_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (x : ℕ) : gS S x ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp [gS]
  | insert q S hq ih =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hqp : q.Prime := hS q (Finset.mem_insert_self _ _)
    unfold gS
    rw [Finset.prod_insert hq]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hqp]
      intro hd
      exact hq ((gS_smooth hS' x).2 q hqp hd)
    · exact Nat.ordProj_dvd x q
    · exact ih hS'

lemma gS_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℕ} (hx : x ≠ 0) : gS S x ≤ x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (gS_dvd hS x)

lemma gS_dvd_pow_of_free {S : Finset ℕ} {k x : ℕ}
    (hfree : ∀ p ∈ S, ¬ p ^ (k + 1) ∣ x) : gS S x ∣ (∏ p ∈ S, p) ^ k := by
  unfold gS
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  apply Nat.pow_dvd_pow
  by_contra hlt
  push Not at hlt
  exact hfree p hp ((Nat.pow_dvd_pow p hlt).trans (Nat.ordProj_dvd x p))

/-- Reciprocal sums of `S`-smooth numbers are bounded by `2^|S|`. -/
theorem recip_sum_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E : Finset ℕ)
    (hE : ∀ u ∈ E, Smooth S u) : ∑ u ∈ E, (1 : ℝ) / u ≤ 2 ^ S.card := by
  induction S using Finset.induction_on generalizing E with
  | empty =>
    have hsub : E ⊆ {1} := by
      intro u hu
      have h := hE u hu
      rw [Finset.mem_singleton, Nat.eq_one_iff_not_exists_prime_dvd]
      intro p hp hpu
      exact absurd (h.2 p hp hpu) (Finset.notMem_empty p)
    calc ∑ u ∈ E, (1 : ℝ) / u ≤ ∑ u ∈ ({1} : Finset ℕ), (1 : ℝ) / u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 2 ^ (∅ : Finset ℕ).card := by simp
  | insert q S hq ih =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hqp : q.Prime := hS q (Finset.mem_insert_self _ _)
    -- decompose u = q^e * w
    set E' := E.image (fun u => ordCompl[q] u)
    set K := E.sup (fun u => u.factorization q)
    have hE' : ∀ w ∈ E', Smooth S w := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hu0 := (hE u hu).1
      refine ⟨(Nat.ordCompl_pos q hu0).ne', fun p hp hpd => ?_⟩
      have hpu : p ∣ u := hpd.trans (Nat.ordCompl_dvd u q)
      rcases Finset.mem_insert.mp ((hE u hu).2 p hp hpu) with h | h
      · exact absurd (h ▸ hpd) (Nat.not_dvd_ordCompl hqp hu0)
      · exact h
    set F := (Finset.range (K + 1)) ×ˢ E'
    have hinj : Set.InjOn (fun u => (u.factorization q, ordCompl[q] u)) (E : Set ℕ) := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      rw [← Nat.ordProj_mul_ordCompl_eq_self a q, ← Nat.ordProj_mul_ordCompl_eq_self b q,
        hab.2, hab.1]
    have himg : E.image (fun u => (u.factorization q, ordCompl[q] u)) ⊆ F := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      simp only [F, Finset.mem_product, Finset.mem_range, E']
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun u => u.factorization q) hu),
        Finset.mem_image_of_mem _ hu⟩
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
    calc ∑ u ∈ E, (1 : ℝ) / u
        = ∑ x ∈ E.image (fun u => (u.factorization q, ordCompl[q] u)),
            (1 : ℝ) / ((q : ℝ) ^ x.1 * x.2) := by
          rw [Finset.sum_image hinj]
          apply Finset.sum_congr rfl
          intro u _
          congr 1
          exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self u q).symm
      _ ≤ ∑ x ∈ F, (1 : ℝ) / ((q : ℝ) ^ x.1 * x.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      _ = (∑ e ∈ Finset.range (K + 1), ((1 : ℝ) / q) ^ e) * ∑ w ∈ E', (1 : ℝ) / w := by
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          rw [div_pow, one_pow, one_div_mul_one_div]
      _ ≤ 2 * 2 ^ S.card := by
          apply mul_le_mul _ (ih hS' E' hE') (Finset.sum_nonneg fun _ _ => by positivity)
            (by norm_num)
          have hx0 : (0 : ℝ) ≤ 1 / q := by positivity
          have hx1 : (1 : ℝ) / q < 1 := by rw [div_lt_one (by linarith)]; linarith
          have := geom_sum_Ico_le_of_lt_one (m := 0) (n := K + 1) hx0 hx1
          rw [Finset.range_eq_Ico]
          refine this.trans ?_
          rw [pow_zero, div_le_iff₀ (by linarith)]
          have : (1 : ℝ) / q ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
      _ = 2 ^ (insert q S).card := by rw [Finset.card_insert_of_notMem hq, pow_succ]; ring

end FactorCounting.Gen
