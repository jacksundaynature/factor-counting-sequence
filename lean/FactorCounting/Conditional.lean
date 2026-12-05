import FactorCounting.NotH2

/-!
# Multiplicities are unbounded; dominance criteria

* `card_divisors_le_two_sqrt`: `τ(n) ≤ 2 √n`.
* `F_bounded_of_occ_le`: if every multiplicity is `≤ B` then every term is `≤ (2B+1)^2`.
* `occ_unbounded` (**L2, unconditional**): for every `B` some value occurs more than `B` times.
* `main_of_dominated` (**dominance criterion**): if for some value `v₀` and some function `g`,
  `occ N v ≤ g (occ N v₀)` for all `N, v`, then every positive integer appears. (With `v₀ = 3`
  this is the data law "3 is the most frequent value" of notes/02 §2, M2.)
-/

namespace FactorCounting

open Filter

lemma card_divisors_le_two_sqrt (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  set s := Nat.sqrt n
  have hsub : n.divisors ⊆ Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (n / ·) := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [Finset.mem_union, Finset.mem_image]
    by_cases hds : d ≤ s
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hd0, hds⟩)
    · right
      obtain ⟨e, he⟩ := hdn
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hn0 he)
      refine ⟨e, Finset.mem_Icc.mpr ⟨he0, ?_⟩, ?_⟩
      · by_contra hes
        push Not at hds hes
        have h1 : (s + 1) * (s + 1) ≤ d * e := Nat.mul_le_mul hds hes
        have h2 := Nat.lt_succ_sqrt' n
        rw [← he] at h1
        nlinarith
      · rw [he, Nat.mul_div_cancel _ he0]
  calc n.divisors.card ≤ (Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (n / ·)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 s).card + ((Finset.Icc 1 s).image (n / ·)).card := Finset.card_union_le _ _
    _ ≤ s + s := by
        have h1 : (Finset.Icc 1 s).card = s := by simp
        have h2 := Finset.card_image_le (s := Finset.Icc 1 s) (f := (n / ·))
        omega
    _ = 2 * s := by ring

lemma F_succ_le_of_occ_le {B : ℕ} (hB : ∀ N v, occ N v ≤ B) (n : ℕ) :
    F (n + 1) ≤ B * (2 * Nat.sqrt (F n)) := by
  rw [F_succ_sum]
  calc ∑ d ∈ (F n).divisors, occ n d ≤ ∑ _d ∈ (F n).divisors, B := Finset.sum_le_sum fun d _ => hB n d
    _ = (F n).divisors.card * B := by simp
    _ ≤ (2 * Nat.sqrt (F n)) * B := Nat.mul_le_mul_right _ (card_divisors_le_two_sqrt _)
    _ = B * (2 * Nat.sqrt (F n)) := by ring

/-- If every multiplicity is at most `B`, every term is at most `(2B+1)^2`. -/
theorem F_bounded_of_occ_le {B : ℕ} (hB : ∀ N v, occ N v ≤ B) (n : ℕ) :
    F n ≤ (2 * B + 1) ^ 2 := by
  induction n with
  | zero => rw [F_zero]; exact Nat.one_le_pow _ _ (by omega)
  | succ n ih =>
    have h1 := F_succ_le_of_occ_le hB n
    have h2 : Nat.sqrt (F n) ≤ 2 * B + 1 := by
      calc Nat.sqrt (F n) ≤ Nat.sqrt ((2 * B + 1) ^ 2) := Nat.sqrt_le_sqrt ih
        _ = 2 * B + 1 := by rw [sq]; exact Nat.sqrt_eq (2 * B + 1)
    calc F (n + 1) ≤ B * (2 * Nat.sqrt (F n)) := h1
      _ ≤ B * (2 * (2 * B + 1)) := by gcongr
      _ ≤ (2 * B + 1) ^ 2 := by nlinarith

/-- **L2 (unconditional).** Multiplicities are unbounded. -/
theorem occ_unbounded (B : ℕ) : ∃ N v, B < occ N v := by
  by_contra h
  push Not at h
  -- F is bounded, hence some value recurs, hence (H2 ⇒ Main ⇒ 3 recurs) occ of 3 is unbounded
  have hb := F_bounded_of_occ_le h
  have hnt : ¬ Tendsto F atTop atTop := by
    intro ht
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ht) ((2 * B + 1) ^ 2 + 1)
    have := hb N; have := hN N le_rfl; omega
  have h3 := threeRecurs_of_main (main_iff_not_tendsto.mpr hnt)
  -- B + 1 occurrences of 3 give occ > B
  have key : ∀ k, ∃ N, k ≤ occ N 3 := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, hn, fn⟩ := h3 N
      refine ⟨n, ?_⟩
      rw [occ_split 3 hn.le]
      have : n ∈ (Finset.Ico (N + 1) (n + 1)).filter (fun j => F j = 3) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, fn⟩
      have := Finset.card_pos.mpr ⟨n, this⟩
      omega
  obtain ⟨N, hN⟩ := key (B + 1)
  have := h N 3
  omega

/-- Under NOT-H2 the multiplicity of each value is bounded in time. -/
lemma occ_bounded_of_notH2 (h : NotH2) (v : ℕ) : ∃ C, ∀ N, occ N v ≤ C := by
  obtain ⟨T, hT⟩ := h v
  refine ⟨occ T v, fun N => ?_⟩
  rcases le_or_gt N T with hNT | hNT
  · exact (show occ N v ≤ occ T v by rw [occ_split v hNT]; omega)
  · rw [occ_split v hNT.le]
    have : (Finset.Ico (T + 1) (N + 1)).filter (fun j => F j = v) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
      intro hj; exact hT j (by omega)
    rw [this]; simp

/-- **Dominance criterion.** If the multiplicity of one value controls all multiplicities, every
positive integer appears. -/
theorem main_of_dominated (v₀ : ℕ) (g : ℕ → ℕ) (hg : ∀ N v, occ N v ≤ g (occ N v₀)) : Main := by
  by_contra hm
  obtain ⟨C, hC⟩ := occ_bounded_of_notH2 (notH2_of_not_main hm) v₀
  set B := ∑ c ∈ Finset.range (C + 1), g c
  have hB : ∀ N v, occ N v ≤ B := by
    intro N v
    refine (hg N v).trans ?_
    exact Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hC N)))
  obtain ⟨N, v, hv⟩ := occ_unbounded B
  have := hB N v
  omega

end FactorCounting
