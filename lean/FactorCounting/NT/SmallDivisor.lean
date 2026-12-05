import Mathlib

/-!
# L5, combinatorial part: small divisors of integers with many prime factors (Mathlib only)

* `minFac_pow_cardFactors_le`: `(minFac m)^Ω(m) ≤ m` for `m ≥ 1`.
* `exists_small_divisor`: if `1 ≤ m`, `j ≤ K ≤ Ω m`, there is `d ∣ m` with `Ω d = j` and
  `d^K ≤ m^j` (`d` = product of the `j` smallest prime factors, built by peeling `minFac`).
* `sd_card_multiples_Ico_le`: `#{m ∈ [a, a+H) : d ∣ m} ≤ H/d + 1` (`1 ≤ a`, `1 ≤ d`).
* `card_covered_le`: `#{m ∈ [a, a+H) : ∃ d ∈ 𝒟, d ∣ m} ≤ Σ_{d ∈ 𝒟} (H/d + 1)` (all `d ≥ 1`).
* `card_bigOmega_le`: if `1 ≤ a`, `a + H ≤ N + 2`, `1 ≤ K`, `j ≤ K`, `(N+1)^j ≤ D^K`, then
  `#{m ∈ [a, a+H) : K ≤ Ω m} ≤ Σ_{d ∈ [1,D], Ω d = j} (H/d + 1)`.
* `card_bigOmega_le_real`: the same, `≤ H · Σ_{d ∈ [1,D], Ω d = j} 1/d + D`.
-/

namespace FactorCounting

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

lemma sd_minFac_split {v : ℕ} (hv : 2 ≤ v) :
    v = v.minFac * (v / v.minFac) ∧ (v.minFac).Prime ∧ 1 ≤ v / v.minFac ∧ v / v.minFac < v ∧
      Ω v = Ω (v / v.minFac) + 1 := by
  have hp : (v.minFac).Prime := Nat.minFac_prime (by omega)
  have hdv := Nat.minFac_dvd v
  have heq : v = v.minFac * (v / v.minFac) := (Nat.mul_div_cancel' hdv).symm
  have hy : 1 ≤ v / v.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
  refine ⟨heq, hp, hy, Nat.div_lt_self (by omega) hp.one_lt, ?_⟩
  conv_lhs => rw [heq]
  rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_eq_one_iff_prime.mpr hp]
  omega

/-- `(minFac m)^Ω(m) ≤ m`. -/
lemma minFac_pow_cardFactors_le {m : ℕ} (hm : 1 ≤ m) : m.minFac ^ Ω m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
  · simp
  · obtain ⟨heq, hp, hy, hlt, hΩ⟩ := sd_minFac_split h2
    set p := m.minFac
    set y := m / p
    have hyb := ih y hlt hy
    have hpy : p ^ Ω y ≤ y := by
      rcases (show y = 1 ∨ 2 ≤ y by omega) with h1 | hy2
      · rw [h1]; simp
      · have hle : p ≤ y.minFac := by
          apply Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
          exact (Nat.minFac_dvd y).trans (heq ▸ Dvd.intro_left p rfl)
        exact (Nat.pow_le_pow_left hle _).trans hyb
    rw [hΩ, pow_succ]
    calc p ^ Ω y * p ≤ y * p := Nat.mul_le_mul_right _ hpy
      _ = m := by rw [mul_comm]; exact heq.symm

/-- The geometric-mean claim: a divisor with exactly `j` prime factors and `d^K ≤ m^j`. -/
theorem exists_small_divisor {m j K : ℕ} (hm : 1 ≤ m) (hjK : j ≤ K) (hK : K ≤ Ω m) :
    ∃ d, d ∣ m ∧ Ω d = j ∧ d ^ K ≤ m ^ j := by
  induction m using Nat.strong_induction_on generalizing j K with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨1, one_dvd _, by simp, by simp⟩
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m = 1 := by omega
    subst this; simp at hK; omega
  obtain ⟨heq, hp, hy, hlt, hΩ⟩ := sd_minFac_split hm2
  set p := m.minFac
  set y := m / p
  obtain ⟨d', hd'y, hΩd', hd'pow⟩ :=
    ih y hlt hy (j := j - 1) (K := K - 1) (by omega) (by omega)
  refine ⟨p * d', ?_, ?_, ?_⟩
  · rw [heq]; exact Nat.mul_dvd_mul_left p hd'y
  · rw [cardFactors_mul hp.ne_zero (by rintro rfl; simp at hd'y; omega),
      cardFactors_eq_one_iff_prime.mpr hp, hΩd']; omega
  · -- B: p^(K-1) ≤ y
    have hB : p ^ (K - 1) ≤ y := by
      have h1 : p ^ (K - 1) ≤ p ^ Ω y := Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : p ^ Ω y ≤ y := by
        rcases (show y = 1 ∨ 2 ≤ y by omega) with h1 | hy2
        · rw [h1]; simp
        · have hle : p ≤ y.minFac := by
            apply Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
            exact (Nat.minFac_dvd y).trans (heq ▸ Dvd.intro_left p rfl)
          exact (Nat.pow_le_pow_left hle _).trans (minFac_pow_cardFactors_le hy)
      exact h1.trans h2
    rw [heq]
    rcases (show K = 1 ∨ 2 ≤ K by omega) with hK1 | hK2
    · -- K = 1, j = 1, d' = 1
      subst hK1
      have hj1 : j = 1 := by omega
      subst hj1
      have : d' = 1 := by
        simp at hΩd'
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · subst h0; simp at hd'y; omega
        · rcases (show d' = 1 ∨ 2 ≤ d' by omega) with h | h
          · exact h
          · exfalso
            have := cardFactors_pos_iff_one_lt.mpr (show 1 < d' by omega)
            omega
      subst this
      simp only [mul_one, pow_one]
      exact Nat.le_mul_of_pos_right p (by omega)
    · -- raise both sides to the (K-1)-th power
      have hK1 : K - 1 ≠ 0 := by omega
      rw [← pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hK1]
      simp only [← pow_mul, mul_pow]
      -- (p^K)^(K-1) (d'^K)^(K-1) ≤ (p^j)^(K-1) (y^j)^(K-1)
      have hA : d' ^ (K * (K - 1)) ≤ y ^ (K * (j - 1)) := by
        rw [mul_comm K (K - 1), mul_comm K (j - 1), pow_mul, pow_mul]
        exact Nat.pow_le_pow_left hd'pow K
      have hBB : p ^ ((K - j) * (K - 1)) ≤ y ^ (K - j) := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hB _
      -- exponents bookkeeping
      have e1 : K * (K - 1) = j * (K - 1) + (K - j) * (K - 1) := by
        rw [← add_mul]; congr 1; omega
      have e2 : j * (K - 1) = K * (j - 1) + (K - j) := by
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [show K' + 1 - (j' + 1) = K' - j' by omega]
        have : j' ≤ K' := by omega
        zify [this]; ring
      calc p ^ (K * (K - 1)) * d' ^ (K * (K - 1))
          = p ^ (j * (K - 1)) * p ^ ((K - j) * (K - 1)) * d' ^ (K * (K - 1)) := by
            rw [← pow_add, ← e1]
        _ ≤ p ^ (j * (K - 1)) * y ^ (K - j) * y ^ (K * (j - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hBB) hA
        _ = p ^ (j * (K - 1)) * y ^ (j * (K - 1)) := by rw [e2, pow_add]; ring

/-- Multiples of `d` in `[a, a+H)` number at most `H/d + 1`. -/
lemma sd_card_multiples_Ico_le {a H d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) :
    ((Finset.Ico a (a + H)).filter (fun m => d ∣ m)).card ≤ H / d + 1 := by
  classical
  set x := a - 1
  have hsub : (Finset.Ico a (a + H)).filter (fun m => d ∣ m) ⊆
      ((Finset.Ioc 0 (x + H)).filter (fun m => d ∣ m)) \ ((Finset.Ioc 0 x).filter (fun m => d ∣ m)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_Ioc] at hm ⊢
    refine ⟨⟨⟨by omega, by omega⟩, hm.2⟩, ?_⟩
    rintro ⟨⟨_, h⟩, _⟩; omega
  have hsub2 : (Finset.Ioc 0 x).filter (fun m => d ∣ m) ⊆ (Finset.Ioc 0 (x + H)).filter (fun m => d ∣ m) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hsub2, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hdp : 0 < d := hd
  have h1 := Nat.lt_div_mul_add (a := x) hdp
  have h2 := Nat.lt_div_mul_add (a := H) hdp
  have h3 : (x + H) / d < x / d + H / d + 2 := by
    rw [Nat.div_lt_iff_lt_mul hdp]
    have : (x / d + H / d + 2) * d = x / d * d + H / d * d + 2 * d := by ring
    rw [this]; omega
  generalize (x + H) / d = q3 at hc h3
  generalize x / d = q1 at hc h3
  generalize H / d = q2 at hc h3 ⊢
  omega

/-- Covering count by a finite family of moduli. -/
theorem card_covered_le {a H : ℕ} (ha : 1 ≤ a) (𝒟 : Finset ℕ) (h𝒟 : ∀ d ∈ 𝒟, 1 ≤ d) :
    ((Finset.Ico a (a + H)).filter (fun m => ∃ d ∈ 𝒟, d ∣ m)).card ≤ ∑ d ∈ 𝒟, (H / d + 1) := by
  classical
  have hsub : (Finset.Ico a (a + H)).filter (fun m => ∃ d ∈ 𝒟, d ∣ m) ⊆
      𝒟.biUnion (fun d => (Finset.Ico a (a + H)).filter (fun m => d ∣ m)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hm ⊢
    obtain ⟨hI, d, hd, hdm⟩ := hm
    exact ⟨d, hd, hI, hdm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ 𝒟, ((Finset.Ico a (a + H)).filter (fun m => d ∣ m)).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ 𝒟, (H / d + 1) :=
        Finset.sum_le_sum fun d hd => sd_card_multiples_Ico_le ha (h𝒟 d hd)

/-- The small-divisor family. -/
def smallDiv (D j : ℕ) : Finset ℕ := (Finset.Icc 1 D).filter (fun d => Ω d = j)

/-- Integers with at least `K` prime factors in `[a, a+H) ⊆ [1, N+2)` are covered by `smallDiv D j`. -/
theorem card_bigOmega_le {a H N K j D : ℕ} (ha : 1 ≤ a) (haH : a + H ≤ N + 2) (hK : 1 ≤ K)
    (hjK : j ≤ K) (hD : (N + 1) ^ j ≤ D ^ K) :
    ((Finset.Ico a (a + H)).filter (fun m => K ≤ Ω m)).card ≤
      ∑ d ∈ smallDiv D j, (H / d + 1) := by
  classical
  refine le_trans (Finset.card_le_card ?_) (card_covered_le ha (smallDiv D j) ?_)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
    obtain ⟨⟨hma, hmH⟩, hΩ⟩ := hm
    refine ⟨⟨hma, hmH⟩, ?_⟩
    obtain ⟨d, hdm, hΩd, hpow⟩ := exists_small_divisor (by omega : 1 ≤ m) hjK hΩ
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
    have hdD : d ≤ D := by
      have : d ^ K ≤ D ^ K :=
        hpow.trans ((Nat.pow_le_pow_left (by omega : m ≤ N + 1) j).trans hD)
      exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by omega)).mp this
    refine ⟨d, ?_, hdm⟩
    simp only [smallDiv, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hd1, hdD⟩, hΩd⟩
  · intro d hd
    simp only [smallDiv, Finset.mem_filter, Finset.mem_Icc] at hd
    exact hd.1.1

/-- Real form: `#{m ∈ [a, a+H) : K ≤ Ω m} ≤ H · Σ_{d ∈ smallDiv D j} 1/d + D`. -/
theorem card_bigOmega_le_real {a H N K j D : ℕ} (ha : 1 ≤ a) (haH : a + H ≤ N + 2) (hK : 1 ≤ K)
    (hjK : j ≤ K) (hD : (N + 1) ^ j ≤ D ^ K) :
    (((Finset.Ico a (a + H)).filter (fun m => K ≤ Ω m)).card : ℝ) ≤
      H * ∑ d ∈ smallDiv D j, (1 / (d : ℝ)) + D := by
  have h := card_bigOmega_le ha haH hK hjK hD
  have hcast : (((Finset.Ico a (a + H)).filter (fun m => K ≤ Ω m)).card : ℝ) ≤
      ∑ d ∈ smallDiv D j, ((H / d : ℕ) + 1 : ℝ) := by exact_mod_cast h
  refine hcast.trans ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  gcongr with d hd
  · rw [mul_one_div]; exact Nat.cast_div_le
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (smallDiv D j).card ≤ D := by
      calc (smallDiv D j).card ≤ (Finset.Icc 1 D).card := Finset.card_filter_le _ _
        _ = D := by simp
    exact_mod_cast this

end FactorCounting
