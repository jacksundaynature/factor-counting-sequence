import FactorCounting.Sqf.Rank

/-!
# Weight bound: the squarefree analogue of Theorem A (notes/06 §6.4(a)(v))

`W A k = 2 (3A)^k k!`, `ω x = #primeFactors x`.
* `card_divisors_omega_le`: a squarefree `s` has at most `C(ω s, j)` divisors with `ω = j`.
* `sum_proper_divisors_le`: `Σ_{d ∣ s, d ≠ s} f (ω d) ≤ Σ_{j < ω s} C(ω s, j) f j` for squarefree `s`.
* `weight_step`: `A (1 + Σ_{j<k} C(k,j) W A j) ≤ W A k` for `k ≥ 1`, `A ≥ 1`.
* **`sqf_theoremA`**: if 3 occurs only finitely often, there is `A ≥ 1` with
  `cnt n v ≤ 2 (3A)^{ω(e v)} ω(e v)!` for all `n` and all `v ≥ 1`.
-/

namespace FactorCounting.Sqf

open Finset

/-- Number of distinct prime factors. -/
def om (x : ℕ) : ℕ := x.primeFactors.card

/-- The weight. -/
def W (A k : ℕ) : ℕ := 2 * (3 * A) ^ k * k.factorial

lemma geom_le {A : ℕ} (hA : 1 ≤ A) (k : ℕ) : 2 * A * ∑ j ∈ range k, (3 * A) ^ j ≤ (3 * A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    have h3 : 1 + 2 * A ≤ 3 * A := by omega
    have : (3 * A) ^ k + 2 * A * (3 * A) ^ k ≤ (3 * A) ^ k * (3 * A) :=
      calc (3 * A) ^ k + 2 * A * (3 * A) ^ k = (3 * A) ^ k * (1 + 2 * A) := by ring
        _ ≤ (3 * A) ^ k * (3 * A) := Nat.mul_le_mul_left _ h3
    omega

lemma choose_mul_factorial_le {k j : ℕ} (hj : j ≤ k) : k.choose j * j.factorial ≤ k.factorial := by
  have := Nat.choose_mul_factorial_mul_factorial hj
  calc k.choose j * j.factorial ≤ k.choose j * j.factorial * (k - j).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = k.factorial := this

theorem weight_step {A k : ℕ} (hA : 1 ≤ A) (hk : 1 ≤ k) :
    A * (1 + ∑ j ∈ range k, k.choose j * W A j) ≤ W A k := by
  have hterm : ∀ j ∈ range k, A * (k.choose j * W A j) ≤ k.factorial * (2 * A * (3 * A) ^ j) := by
    intro j hj
    rw [mem_range] at hj
    have := choose_mul_factorial_le hj.le
    unfold W
    calc A * (k.choose j * (2 * (3 * A) ^ j * j.factorial))
        = (k.choose j * j.factorial) * (2 * A * (3 * A) ^ j) := by ring
      _ ≤ k.factorial * (2 * A * (3 * A) ^ j) := Nat.mul_le_mul_right _ this
  have hsum : A * ∑ j ∈ range k, k.choose j * W A j ≤ k.factorial * (3 * A) ^ k := by
    rw [mul_sum]
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum, ← mul_sum]
    exact Nat.mul_le_mul_left _ (geom_le hA k)
  have hA3 : A ≤ k.factorial * (3 * A) ^ k := by
    have h1 : 3 * A ≤ (3 * A) ^ k := Nat.le_self_pow (by omega) _
    have h2 : (3 * A) ^ k ≤ k.factorial * (3 * A) ^ k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    omega
  rw [show W A k = 2 * (3 * A) ^ k * k.factorial from rfl]
  have : 2 * (3 * A) ^ k * k.factorial = k.factorial * (3 * A) ^ k + k.factorial * (3 * A) ^ k := by ring
  rw [this, mul_add, mul_one]
  omega

lemma eq_of_primeFactors_eq {d s : ℕ} (hd : Squarefree d) (hs : Squarefree s)
    (h : d.primeFactors = s.primeFactors) : d = s := by
  rw [← Nat.prod_primeFactors_of_squarefree hd, ← Nat.prod_primeFactors_of_squarefree hs, h]

theorem card_divisors_omega_le {s : ℕ} (hs : Squarefree s) (j : ℕ) :
    ((s.divisors).filter (fun d => om d = j)).card ≤ (om s).choose j := by
  unfold om
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun d => d.primeFactors) ?_ ?_
  · intro d hd
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hd
    simp only [mem_coe, mem_powersetCard]
    exact ⟨Nat.primeFactors_mono hd.1.1 hd.1.2, hd.2⟩
  · intro x hx y hy hxy
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hx hy
    exact eq_of_primeFactors_eq (hs.squarefree_of_dvd hx.1.1) (hs.squarefree_of_dvd hy.1.1) hxy

theorem sum_proper_divisors_le {s : ℕ} (hs : Squarefree s) (f : ℕ → ℕ) :
    ∑ d ∈ s.divisors.erase s, f (om d) ≤ ∑ j ∈ range (om s), (om s).choose j * f j := by
  have hs0 : s ≠ 0 := hs.ne_zero
  rw [sum_comp (f := f) (g := om)]
  -- the values `om d` of proper divisors lie in `range (om s)`
  have himg : (s.divisors.erase s).image om ⊆ range (om s) := by
    intro j hj
    simp only [mem_image, mem_erase, Nat.mem_divisors] at hj
    obtain ⟨d, ⟨hne, hds, -⟩, rfl⟩ := hj
    rw [mem_range]
    have hsub : d.primeFactors ⊆ s.primeFactors := Nat.primeFactors_mono hds hs0
    rcases (card_le_card hsub).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (eq_of_primeFactors_eq (hs.squarefree_of_dvd hds) hs (eq_of_subset_of_card_le hsub heq.ge)) hne
  refine (sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Nat.zero_le _)).trans ?_
  apply sum_le_sum
  intro j _
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((card_le_card ?_).trans (card_divisors_omega_le hs j))
  intro d hd
  simp only [mem_filter, mem_erase] at hd ⊢
  exact ⟨hd.1.2, hd.2⟩

/-- Events of smaller related values are bounded by the counters of those values. -/
lemma Ev_le_sum (n v : ℕ) (hv : 1 ≤ v) :
    Ev n v ≤ ∑ u ∈ (Icc 1 v).filter (fun u => sq u v ∧ u ≠ v), cnt n u := by
  classical
  rw [Ev_def, card_eq_sum_card_fiberwise (f := a) (t := (Icc 1 v).filter (fun u => sq u v ∧ u ≠ v))]
  · apply sum_le_sum
    intro u _
    rw [cnt_def]
    apply card_le_card
    intro j hj
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1.1, hj.2 ▸ refl_of sq _⟩
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    simp only [mem_coe, mem_filter, mem_Icc]
    have hpos := a_pos j
    refine ⟨⟨hpos, ?_⟩, hj.2⟩
    have hle : e (a j) ≤ e v := Nat.le_of_dvd (e_pos v) hj.2.1
    exact (e_le_e hpos hv).mp hle

lemma cnt_one (n : ℕ) : cnt n 1 ≤ 2 := by
  rw [cnt_def]
  calc ((range (n + 1)).filter (fun j => sq (a j) 1)).card ≤ (range 2).card := by
        apply card_le_card
        intro j hj
        simp only [mem_filter, mem_range] at hj ⊢
        have := eq_one_of_sq_one (a_pos j) hj.2
        have := (a_eq_one_iff j).mp this
        omega
    _ = 2 := card_range 2

/-- **Theorem A, squarefree world.** -/
theorem sqf_theoremA (h3 : ∃ T, ∀ n > T, a n ≠ 3) :
    ∃ A, 1 ≤ A ∧ ∀ v, 1 ≤ v → ∀ n, cnt n v ≤ W A (om (e v)) := by
  obtain ⟨T, hT⟩ := h3
  set A := (Qm T).divisors.card
  have hA : 1 ≤ A := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := Qm_pos T; omega)⟩
  refine ⟨A, hA, fun v => ?_⟩
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv n
  set k := om (e v) with hk
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · -- e v = 1, so v = 1
    have he : e v = 1 := by
      have := card_eq_zero.mp (show (e v).primeFactors.card = 0 from hk0)
      rcases Nat.primeFactors_eq_empty.mp this with h | h
      · exact absurd h (e_pos v).ne'
      · exact h
    have hv1 : v = 1 := e_inj hv le_rfl (he.trans e_one.symm)
    rw [hv1]
    unfold W; rw [hk0]; simpa using cnt_one n
  · have hrank := cnt_le_rank hT n v
    have hEv := Ev_le_sum n v hv
    set U := (Icc 1 v).filter (fun u => sq u v ∧ u ≠ v)
    have hIH : ∑ u ∈ U, cnt n u ≤ ∑ u ∈ U, W A (om (e u)) := by
      apply sum_le_sum
      intro u hu
      simp only [U, mem_filter, mem_Icc] at hu
      exact ih u (lt_of_le_of_ne hu.1.2 hu.2.2) hu.1.1 n
    have himg : ∑ u ∈ U, W A (om (e u)) = ∑ d ∈ U.image e, W A (om d) := by
      rw [sum_image]
      intro x hx y hy hxy
      simp only [U, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx hy
      exact e_inj hx.1.1 hy.1.1 hxy
    have hsub : U.image e ⊆ (e v).divisors.erase (e v) := by
      intro d hd
      simp only [U, mem_image, mem_filter, mem_Icc] at hd
      obtain ⟨u, ⟨⟨hu1, _⟩, hsq, hne⟩, rfl⟩ := hd
      simp only [mem_erase, Nat.mem_divisors]
      exact ⟨fun h => hne (e_inj hu1 hv h), hsq, (e_pos v).ne'⟩
    have hdiv := sum_proper_divisors_le (e_sqf v) (W A)
    have hchain : Ev n v ≤ ∑ j ∈ range k, k.choose j * W A j := by
      calc Ev n v ≤ ∑ u ∈ U, cnt n u := hEv
        _ ≤ ∑ u ∈ U, W A (om (e u)) := hIH
        _ = ∑ d ∈ U.image e, W A (om d) := himg
        _ ≤ ∑ d ∈ (e v).divisors.erase (e v), W A (om d) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ ≤ ∑ j ∈ range k, k.choose j * W A j := hdiv
    calc cnt n v ≤ A * (1 + Ev n v) := hrank
      _ ≤ A * (1 + ∑ j ∈ range k, k.choose j * W A j) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ W A k := weight_step hA hk1

end FactorCounting.Sqf
