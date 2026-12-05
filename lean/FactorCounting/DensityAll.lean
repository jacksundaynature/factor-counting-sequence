import FactorCounting.MainTheorem
import FactorCounting.DensityThree

/-!
# Theorem D, finite form (notes/05 §12): occurrences of `v` are controlled by integers with few small divisors

* `pred_few_divisors`: if every `w ∈ [2, z]` occurred by time `nz`, `nz < n`, `F (n+1) = v` and
  `F n > z`, then `F n` has at most `v - 3` divisors in `[2, z]` (the `2` is `occ n 1 = 2`, and
  `occ n (F n) ≥ 1` counts the current term).
* `occ_le_few`: under the same hypothesis on `nz`, for every `N`,
  `occ N v ≤ (nz + 3) + z + #{x ≤ N : #{d ∈ [2, z] : d ∣ x} ≤ v - 3}` (pair injectivity).
* `occ_le_few'`: the same with `nz` supplied by `main` (every positive integer occurs): for all
  `z` and `v` there is `C` with `occ N v ≤ C + #{x ≤ N : #{d ∈ [2, z] : d ∣ x} ≤ v - 3}` for all `N`.

The qualitative corollary `occ N v = o(N)` is `density_zero` (DensityZero.lean); an explicit rate
`occ N v ≤ C_v N (log₂ log₂ N + 1)^(v-1) / log₂ N` (`v ≥ 4`) is `Rate.occ_rate` (DensityRate.lean, notes/04).
Not formalised in this file: the density statement that `#{x ≤ N : few divisors in [2, z]} ≤ δ_z N + O_z(1)`
with `δ_z → 0` (it needs `Σ 1/p = ∞` and an inclusion–exclusion over the primes `≤ z`); with it,
`occ N v = o(N)` follows at once.
-/

namespace FactorCounting

open Finset

/-- Integers `x ≤ N` with at most `k` divisors in `[2, z]`. -/
def fewSet (N z k : ℕ) : Finset ℕ :=
  (range (N + 1)).filter (fun x => ((Icc 2 z).filter (fun d => d ∣ x)).card ≤ k)

theorem pred_few_divisors {z nz n v : ℕ} (hseen : ∀ w, 2 ≤ w → w ≤ z → ∃ j ≤ nz, F j = w)
    (hn : nz < n) (h1 : 2 ≤ n) (hv : F (n + 1) = v) (hx : z < F n) :
    ((Icc 2 z).filter (fun d => d ∣ F n)).card ≤ v - 3 := by
  classical
  have hsum : F (n + 1) = 2 + ∑ d ∈ (F n).divisors.erase 1, occ n d := F_succ_two_add (by omega)
  have hx0 : F n ≠ 0 := (F_pos n).ne'
  have hxS : F n ∉ (Icc 2 z).filter (fun d => d ∣ F n) := by
    simp only [mem_filter, mem_Icc, not_and]; intro h; omega
  have hsub : insert (F n) ((Icc 2 z).filter (fun d => d ∣ F n)) ⊆ (F n).divisors.erase 1 := by
    intro d hd
    rw [mem_insert] at hd
    rcases hd with rfl | hd
    · exact mem_erase.mpr ⟨F_ne_one h1, Nat.mem_divisors_self _ hx0⟩
    · simp only [mem_filter, mem_Icc] at hd
      exact mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hd.2, hx0⟩⟩
  have hone : ∀ d ∈ insert (F n) ((Icc 2 z).filter (fun d => d ∣ F n)), 1 ≤ occ n d := by
    intro d hd
    rw [mem_insert] at hd
    rcases hd with rfl | hd
    · exact occ_pos_of rfl
    · simp only [mem_filter, mem_Icc] at hd
      obtain ⟨j, hj, hFj⟩ := hseen d hd.1.1 hd.1.2
      exact (occ_pos_of hFj).trans (occ_mono' d (by omega))
  have h1' := card_nsmul_le_sum _ (fun d => occ n d) 1 hone
  have h2 := sum_le_sum_of_subset (f := fun d => occ n d) hsub
  rw [card_insert_of_notMem hxS, smul_eq_mul, mul_one] at h1'
  rw [← hv]; omega

theorem occ_le_few {z nz v : ℕ} (hv : 3 ≤ v) (hseen : ∀ w, 2 ≤ w → w ≤ z → ∃ j ≤ nz, F j = w)
    (N : ℕ) : occ N v ≤ (nz + 3) + z + (fewSet N z (v - 3)).card := by
  classical
  set T := (range (N + 1)).filter (fun t => F t = v)
  set T0 := T.filter (fun t => t ≤ nz + 2)
  set T1 := T.filter (fun t => ¬ t ≤ nz + 2)
  set T1a := T1.filter (fun t => F (t - 1) ≤ z)
  set T1b := T1.filter (fun t => ¬ F (t - 1) ≤ z)
  have hT : occ N v = T.card := rfl
  have e1 : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
  have e2 : T1.card = T1a.card + T1b.card := (card_filter_add_card_filter_not _).symm
  have h0 : T0.card ≤ nz + 3 := by
    calc T0.card ≤ (range (nz + 3)).card := by
          apply card_le_card; intro t ht
          simp only [T0, T, mem_filter, mem_range] at ht ⊢; omega
      _ = nz + 3 := card_range _
  -- injectivity of t ↦ F (t - 1) on T1 (pair injectivity)
  have hinj : ∀ s ⊆ T1, Set.InjOn (fun t => F (t - 1)) s := by
    intro s hs t ht t' ht' heq
    have ht1 := hs ht; have ht1' := hs ht'
    simp only [T1, T, mem_filter, mem_range] at ht1 ht1'
    have := @pair_injective (t - 1) (t' - 1) (by
      simp only at heq ⊢
      rw [show t - 1 + 1 = t by omega, show t' - 1 + 1 = t' by omega, ht1.1.2, ht1'.1.2, heq])
    omega
  have ha : T1a.card ≤ z := by
    have hmaps : ∀ t ∈ T1a, F (t - 1) ∈ Icc 1 z := by
      intro t ht
      simp only [T1a, mem_filter] at ht
      simp only [mem_Icc]; exact ⟨F_pos _, ht.2⟩
    have := card_le_card_of_injOn _ hmaps (hinj T1a (filter_subset _ _))
    simpa using this
  have hb : T1b.card ≤ (fewSet N z (v - 3)).card := by
    have hmaps : ∀ t ∈ T1b, F (t - 1) ∈ fewSet N z (v - 3) := by
      intro t ht
      simp only [T1b, T1, T, mem_filter, mem_range] at ht
      simp only [fewSet, mem_filter, mem_range]
      refine ⟨by have := F_le (t - 1); omega, ?_⟩
      exact pred_few_divisors hseen (by omega) (by omega)
        (by rw [show t - 1 + 1 = t by omega]; exact ht.1.1.2) (by omega)
    exact card_le_card_of_injOn _ hmaps (hinj T1b (fun t ht => (mem_filter.mp ht).1))
  omega

/-- With `main`: for every `z`, `v ≥ 3` there is `C` with
`occ N v ≤ C + #{x ≤ N : #{d ∈ [2, z] : d ∣ x} ≤ v - 3}` for all `N`. -/
theorem occ_le_few' (z v : ℕ) (hv : 3 ≤ v) :
    ∃ C, ∀ N, occ N v ≤ C + (fewSet N z (v - 3)).card := by
  classical
  have hex : ∀ w ∈ Icc 2 z, ∃ j, F j = w := fun w hw => main w (by simp at hw; omega)
  choose! g hg using hex
  set nz := (Icc 2 z).sup g
  have hseen : ∀ w, 2 ≤ w → w ≤ z → ∃ j ≤ nz, F j = w := by
    intro w h2 hz
    have hw : w ∈ Icc 2 z := by simp; omega
    exact ⟨g w, le_sup (f := g) hw, hg w hw⟩
  refine ⟨nz + 3 + z, fun N => ?_⟩
  have := occ_le_few hv hseen N
  omega

end FactorCounting
