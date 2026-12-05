import FactorCounting.NT.Rankin
import FactorCounting.NT.ChebyshevSum

/-!
# Density lemma (notes/04 §28, L5)

AGREED STATEMENT (to be used verbatim as a hypothesis by the window/TheoremF files):

  def jd (N : ℕ) : ℕ := 40 * Nat.log 2 (Nat.log 2 N)
  def Kd (N : ℕ) : ℕ := 200 * jd N
  def Ed (N : ℕ) : ℕ := 2 ^ (Nat.log 2 N / 100)
  theorem density_eventually : ∃ N₀, ∀ N, N₀ ≤ N → ∀ a L : ℕ, a + L ≤ N + 1 → Ed N ≤ L →
    4 * (Nat.log 2 N + 1) * ((Finset.Ioc a (a + L)).filter (fun m => Kd N ≤ Ω m)).card ≤ L

Steps: `small_divisor` (every `m ≠ 0` with `200 j ≤ Ω m` has a divisor `d` with `Ω d = j` and
`d ^ 200 ≤ m`), `count_multiples` (multiples of `d` in `(a, a+L]` are `≤ L/d + 1`), Rankin + Euler product
(`rankin`, `euler_prod_le`), and the final bookkeeping.
-/

namespace FactorCounting.NT

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

lemma cardFactors_list_prod (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) : Ω l.prod = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ p ∈ l, p.Prime := fun p hp => hl p (by simp [hp])
    have h0 : l.prod ≠ 0 := by
      rw [Ne, List.prod_eq_zero_iff]; intro h; exact (hl' 0 h).ne_zero rfl
    rw [List.prod_cons, cardFactors_mul ha.ne_zero h0, cardFactors_apply_prime ha, ih hl',
      List.length_cons]; ring

theorem small_divisor {m j : ℕ} (hm : m ≠ 0) (hK : 200 * j ≤ Ω m) :
    ∃ d, d ∣ m ∧ Ω d = j ∧ d ^ 200 ≤ m := by
  set l := m.primeFactorsList with hl
  have hprime : ∀ p ∈ l, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hlen : 200 * j ≤ l.length := by rw [cardFactors_apply] at hK; exact hK
  have hsort : List.Pairwise (· ≤ ·) l := (Nat.primeFactorsList_sorted m).pairwise
  have hprod : l.prod = m := Nat.prod_primeFactorsList hm
  set a := l.take j
  set b := l.drop j
  have hab : a.prod * b.prod = m := by rw [List.prod_take_mul_prod_drop, hprod]
  refine ⟨a.prod, ⟨b.prod, hab.symm⟩, ?_, ?_⟩
  · rw [cardFactors_list_prod a (fun p hp => hprime p (List.mem_of_mem_take hp))]
    simp [a, List.length_take]; omega
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp [a]; exact Nat.one_le_iff_ne_zero.mpr hm
    -- q = first element of b
    have hblen : 199 * j ≤ b.length := by simp [b, List.length_drop]; omega
    have hbne : b ≠ [] := by
      intro h; rw [h] at hblen; simp at hblen; omega
    obtain ⟨q, hq⟩ : ∃ q, q ∈ b := List.exists_mem_of_ne_nil b hbne
    -- choose q minimal: use b.head
    set q0 := b.head hbne
    have hq0 : q0 ∈ b := List.head_mem hbne
    have hbsort : List.Pairwise (· ≤ ·) b := hsort.drop
    have hq0le : ∀ y ∈ b, q0 ≤ y := by
      intro y hy
      have hb : b = q0 :: b.tail := (List.cons_head_tail hbne).symm
      rw [hb] at hy hbsort
      rcases List.mem_cons.mp hy with h | h
      · rw [h]
      · exact (List.pairwise_cons.mp hbsort).1 y h
    have hale : ∀ x ∈ a, x ≤ q0 := fun x hx =>
      List.Pairwise.rel_of_mem_take_of_mem_drop hsort hx hq0
    have hq1 : 1 ≤ q0 := (hprime q0 (List.mem_of_mem_drop hq0)).one_lt.le
    have halen : a.length = j := by simp [a, List.length_take]; omega
    have ha1 : a.prod ≤ q0 ^ j := by
      have := List.prod_le_pow_card a q0 hale; rwa [halen] at this
    have hb1 : q0 ^ (199 * j) ≤ b.prod := by
      calc q0 ^ (199 * j) ≤ q0 ^ b.length := Nat.pow_le_pow_right hq1 hblen
        _ ≤ b.prod := List.pow_card_le_prod b q0 hq0le
    calc a.prod ^ 200 = a.prod * (a.prod) ^ 199 := by ring
      _ ≤ a.prod * (q0 ^ j) ^ 199 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha1 _)
      _ = a.prod * q0 ^ (199 * j) := by rw [← pow_mul]; ring_nf
      _ ≤ a.prod * b.prod := Nat.mul_le_mul_left _ hb1
      _ = m := hab

/-- multiples of `d ≥ 1` in `(a, a+L]`. -/
theorem count_multiples (a L d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Ioc a (a + L)).filter (fun m => d ∣ m)).card ≤ L / d + 1 := by
  have hsplit : (Finset.Ioc 0 (a + L)).filter (fun m => d ∣ m) =
      (Finset.Ioc 0 a).filter (fun m => d ∣ m) ∪ (Finset.Ioc a (a + L)).filter (fun m => d ∣ m) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint ((Finset.Ioc 0 a).filter (fun m => d ∣ m))
      ((Finset.Ioc a (a + L)).filter (fun m => d ∣ m)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [← hsplit, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at h
  have hdiv : (a + L) / d ≤ a / d + L / d + 1 := by
    have h1 := Nat.div_add_mod a d
    have h2 := Nat.div_add_mod L d
    have h3 := Nat.mod_lt a (by omega : 0 < d)
    have h4 := Nat.mod_lt L (by omega : 0 < d)
    have : (a + L) / d * d ≤ a + L := Nat.div_mul_le_self _ _
    by_contra hc
    have hc' : a / d + L / d + 2 ≤ (a + L) / d := by omega
    have : (a / d + L / d + 2) * d ≤ (a + L) / d * d := Nat.mul_le_mul_right _ hc'
    nlinarith
  omega


/-- divisors with `Ω = j` up to `B`. -/
def Dset (j B : ℕ) : Finset ℕ := (Finset.Icc 1 B).filter (fun d => Ω d = j)

theorem count_le {a L M B j : ℕ} (hM : a + L ≤ M) (hB : M ≤ B ^ 200) :
    ((Finset.Ioc a (a + L)).filter (fun m => 200 * j ≤ Ω m)).card ≤
      ∑ d ∈ Dset j B, (L / d + 1) := by
  classical
  have hsub : (Finset.Ioc a (a + L)).filter (fun m => 200 * j ≤ Ω m) ⊆
      (Dset j B).biUnion (fun d => (Finset.Ioc a (a + L)).filter (fun m => d ∣ m)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    have hm0 : m ≠ 0 := by omega
    obtain ⟨d, hdm, hdj, hd200⟩ := small_divisor hm0 hm.2
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdm; exact hm0 hdm
    have hdB : d ≤ B := by
      have : d ^ 200 ≤ B ^ 200 := le_trans hd200 (le_trans (by omega) hB)
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    simp only [Finset.mem_biUnion, Dset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    exact ⟨d, ⟨⟨Nat.one_le_iff_ne_zero.mpr hd0, hdB⟩, hdj⟩, ⟨hm.1, hdm⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Dset j B, ((Finset.Ioc a (a + L)).filter (fun m => d ∣ m)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Dset j B, (L / d + 1) := by
        apply Finset.sum_le_sum
        intro d hd
        simp only [Dset, Finset.mem_filter, Finset.mem_Icc] at hd
        exact count_multiples a L d hd.1.1

theorem recip_Dset_le {j B mm : ℕ} (hmm : 1 ≤ mm) (hB : B ≤ 2 ^ mm) :
    ∑ d ∈ Dset j B, (1 : ℝ) / d ≤ (2 / 3 : ℝ) ^ j * (4 * Real.exp 12 * (mm : ℝ) ^ 12) := by
  classical
  have hR := rankin (z := (3 / 2 : ℝ)) (by norm_num) (primesUpTo mm) (fun p hp => by
      simp only [primesUpTo, Finset.mem_filter] at hp
      refine ⟨hp.2, ?_⟩
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      linarith) (Dset j B) (fun d hd => by
      simp only [Dset, Finset.mem_filter, Finset.mem_Icc] at hd
      refine ⟨by omega, fun q hq hqd => ?_⟩
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hq⟩
      have := Nat.le_of_dvd (by omega) hqd
      omega)
  have hE := euler_prod_le hmm
  have heq : ∑ d ∈ Dset j B, (1 : ℝ) / d = (2 / 3 : ℝ) ^ j * ∑ d ∈ Dset j B, rw' (3 / 2) d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [Dset, Finset.mem_filter] at hd
    unfold rw'
    rw [hd.2, mul_div_assoc', ← mul_pow]
    norm_num
  rw [heq]
  apply mul_le_mul_of_nonneg_left (le_trans hR hE) (by positivity)


/-! ### Parameters and the final statement -/

def jd (N : ℕ) : ℕ := 40 * Nat.log 2 (Nat.log 2 N)
def Kd (N : ℕ) : ℕ := 200 * jd N
def Ed (N : ℕ) : ℕ := 2 ^ (Nat.log 2 N / 100)

lemma exp12_le : Real.exp 12 ≤ 2 ^ 18 := by
  have h := Real.exp_one_lt_d9
  have h1 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  calc Real.exp 1 ^ 12 ≤ (2.7182818286 : ℝ) ^ 12 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h.le 12
    _ ≤ 2 ^ 18 := by norm_num

lemma two_thirds_pow (t : ℕ) : (2 / 3 : ℝ) ^ (40 * t) ≤ 1 / ((2 : ℝ) ^ t) ^ 23 := by
  calc (2 / 3 : ℝ) ^ (40 * t) = ((2 / 3 : ℝ) ^ 40) ^ t := by rw [pow_mul]
    _ ≤ ((1 / 2 : ℝ) ^ 23) ^ t := pow_le_pow_left₀ (by positivity) (by norm_num) t
    _ = 1 / ((2 : ℝ) ^ t) ^ 23 := by
        rw [← pow_mul, ← pow_mul, one_div_pow, mul_comm]

lemma nat_exp_bound {s : ℕ} (hs : 17 ≤ s) : 3200 * (s + 1) ≤ 2 ^ s := by
  have h1 := Nat.lt_two_pow_self (n := s - 16)
  have h2 : 2 ^ s = 2 ^ (s - 16) * 2 ^ 16 := by rw [← pow_add]; congr 1; omega
  rw [h2]
  have : s - 15 ≤ 2 ^ (s - 16) := by omega
  calc 3200 * (s + 1) ≤ (s - 15) * 2 ^ 16 := by omega
    _ ≤ 2 ^ (s - 16) * 2 ^ 16 := Nat.mul_le_mul_right _ this

/-- The density lemma at an explicit `N ≥ 2^4000`. -/
theorem density_at (N : ℕ) (hN : 2 ^ 4000 ≤ N) : ∀ a L : ℕ, a + L ≤ N + 1 → Ed N ≤ L →
    4 * (Nat.log 2 N + 1) * ((Finset.Ioc a (a + L)).filter (fun m => Kd N ≤ Ω m)).card ≤ L := by
  intro a L haL hL
  classical
  set ℓ := Nat.log 2 N with hℓ
  set t := Nat.log 2 ℓ with ht
  set s := ℓ / 200 with hs
  have hN0 : N ≠ 0 := by have : 0 < 2 ^ 4000 := by positivity
                         omega
  have hℓ4000 : 4000 ≤ ℓ := by
    rw [hℓ]; exact Nat.le_log_of_pow_le (by norm_num) hN
  have hNlt : N < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have htlt : ℓ < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  -- B and the cover condition
  have hB : N + 1 ≤ (2 ^ (s + 1)) ^ 200 := by
    rw [← pow_mul]
    have : ℓ + 1 ≤ (s + 1) * 200 := by omega
    calc N + 1 ≤ 2 ^ (ℓ + 1) := hNlt
      _ ≤ 2 ^ ((s + 1) * 200) := Nat.pow_le_pow_right (by norm_num) this
  have hcount := count_le (j := jd N) (hM := haL) (hB := hB)
  have hK : Kd N = 200 * jd N := rfl
  rw [hK]
  -- real-valued bound
  set C := ((Finset.Ioc a (a + L)).filter (fun m => 200 * jd N ≤ Ω m)).card with hC
  have hmm : 1 ≤ s + 1 := by omega
  have hrec := recip_Dset_le (j := jd N) (B := 2 ^ (s + 1)) hmm le_rfl
  have hDcard : ((Dset (jd N) (2 ^ (s + 1))).card : ℝ) ≤ 2 ^ (s + 1) := by
    have : (Dset (jd N) (2 ^ (s + 1))).card ≤ 2 ^ (s + 1) := by
      calc _ ≤ (Finset.Icc 1 (2 ^ (s + 1))).card := Finset.card_filter_le _ _
        _ = 2 ^ (s + 1) := by simp
    exact_mod_cast this
  have hCreal : (C : ℝ) ≤ L * ((2 / 3 : ℝ) ^ jd N * (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12))
      + 2 ^ (s + 1) := by
    have h1 : (C : ℝ) ≤ ∑ d ∈ Dset (jd N) (2 ^ (s + 1)), ((L / d + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcount
    have h2 : ∑ d ∈ Dset (jd N) (2 ^ (s + 1)), ((L / d + 1 : ℕ) : ℝ) ≤
        ∑ d ∈ Dset (jd N) (2 ^ (s + 1)), ((L : ℝ) * (1 / d) + 1) := by
      apply Finset.sum_le_sum
      intro d hd
      simp only [Dset, Finset.mem_filter, Finset.mem_Icc] at hd
      push_cast
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1.1
      have : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / d := Nat.cast_div_le
      rw [mul_one_div]; linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have hL0 : (0 : ℝ) ≤ L := by positivity
    calc (C : ℝ) ≤ _ := le_trans h1 h2
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hrec hL0) hDcard
  -- (i) the density factor
  have hℓr : (4000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ4000
  have hs1 : ((s + 1 : ℕ) : ℝ) ≤ ℓ := by
    have : s + 1 ≤ ℓ := by omega
    exact_mod_cast this
  have h2t : (ℓ : ℝ) / 2 ≤ (2 : ℝ) ^ t := by
    have : (ℓ : ℝ) < 2 ^ (t + 1) := by exact_mod_cast htlt
    rw [pow_succ] at this; linarith
  have hX : 4 * ((ℓ : ℝ) + 1) * ((2 / 3 : ℝ) ^ jd N * (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12))
      ≤ 1 / 2 := by
    have hj : jd N = 40 * t := rfl
    rw [hj]
    have hp1 := two_thirds_pow t
    have hℓpos : (0 : ℝ) < ℓ := by linarith
    have ht23 : ((ℓ : ℝ) / 2) ^ 23 ≤ ((2 : ℝ) ^ t) ^ 23 :=
      pow_le_pow_left₀ (by positivity) h2t 23
    have hp2 : (2 / 3 : ℝ) ^ (40 * t) ≤ 1 / ((ℓ : ℝ) / 2) ^ 23 :=
      le_trans hp1 (one_div_le_one_div_of_le (by positivity) ht23)
    have hm12 : ((s + 1 : ℕ) : ℝ) ^ 12 ≤ (ℓ : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by positivity) hs1 12
    have he := exp12_le
    have hle : 4 * ((ℓ : ℝ) + 1) * ((2 / 3 : ℝ) ^ (40 * t) * (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12))
        ≤ 4 * (2 * (ℓ : ℝ)) * ((1 / ((ℓ : ℝ) / 2) ^ 23) * (4 * 2 ^ 18 * (ℓ : ℝ) ^ 12)) := by
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      apply mul_le_mul hp2 _ (by positivity) (by positivity)
      apply mul_le_mul (by linarith) hm12 (by positivity) (by positivity)
    have hkey : 4 * (2 * (ℓ : ℝ)) * ((1 / ((ℓ : ℝ) / 2) ^ 23) * (4 * 2 ^ 18 * (ℓ : ℝ) ^ 12))
        = 2 ^ 46 / (ℓ : ℝ) ^ 10 := by
      field_simp; ring
    refine le_trans hle (le_of_eq_of_le hkey ?_)
    rw [div_le_iff₀ (by positivity)]
    have : (4000 : ℝ) ^ 10 ≤ (ℓ : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hℓr 10
    nlinarith
  -- (ii) the additive term
  have hEL : (2 : ℝ) ^ (2 * s) ≤ L := by
    have h1 : 2 * s ≤ ℓ / 100 := by omega
    have h2 : 2 ^ (2 * s) ≤ L := le_trans (Nat.pow_le_pow_right (by norm_num) h1) hL
    exact_mod_cast h2
  have hY : 4 * ((ℓ : ℝ) + 1) * 2 ^ (s + 1) ≤ (L : ℝ) / 2 := by
    have hs17 : 17 ≤ s := by omega
    have hnb := nat_exp_bound hs17
    have hl1 : ℓ + 1 ≤ 200 * (s + 1) := by omega
    have : 16 * (ℓ + 1) ≤ 2 ^ s := by omega
    have hr : (16 : ℝ) * ((ℓ : ℝ) + 1) ≤ 2 ^ s := by exact_mod_cast this
    have h2s : (2 : ℝ) ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
    have hps : (0 : ℝ) < 2 ^ s := by positivity
    rw [pow_succ] at *
    nlinarith
  -- combine
  have hfin : 4 * ((ℓ : ℝ) + 1) * C ≤ L := by
    have hL0 : (0 : ℝ) ≤ L := by positivity
    calc 4 * ((ℓ : ℝ) + 1) * C ≤ 4 * ((ℓ : ℝ) + 1) * (L * ((2 / 3 : ℝ) ^ jd N *
          (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12)) + 2 ^ (s + 1)) :=
          mul_le_mul_of_nonneg_left hCreal (by positivity)
      _ = L * (4 * ((ℓ : ℝ) + 1) * ((2 / 3 : ℝ) ^ jd N *
          (4 * Real.exp 12 * ((s + 1 : ℕ) : ℝ) ^ 12))) + 4 * ((ℓ : ℝ) + 1) * 2 ^ (s + 1) := by ring
      _ ≤ L * (1 / 2) + (L : ℝ) / 2 := add_le_add (mul_le_mul_of_nonneg_left hX hL0) hY
      _ = L := by ring
  exact_mod_cast hfin

theorem density_eventually : ∃ N₀, ∀ N, N₀ ≤ N → ∀ a L : ℕ, a + L ≤ N + 1 → Ed N ≤ L →
    4 * (Nat.log 2 N + 1) * ((Finset.Ioc a (a + L)).filter (fun m => Kd N ≤ Ω m)).card ≤ L :=
  ⟨2 ^ 4000, density_at⟩

end FactorCounting.NT
