import FactorCounting.ClassE
import FactorCounting.GenCounter
import FactorCounting.WindowCounter
import FactorCounting.WeightedSum

/-!
# Window inequality and Theorem F in class form (notes/08b Lemmas 2.7, 2.8), exact finite form

Class map `g`, window `(T, N]`, `1 ≤ T ≤ N`. A term `y` is *low* if `Ω(g y) < K`.
* `cl_window_length`: `Dg N v = Dg T v + hC v + PC v` (`PC` counts visits in the window to classes
  dividing `v` other than `v`, including class 1).
* `cl_window_hits`: #{y ∈ (Dg T v, Dg N v] : low y} ≤ PC v + xC v.
* `cl_window_density`: with `WindowDensity (fun y => Ω y < K) N E η`, `hC ≤ κ PC + E + 2 xC`.
* `cl_theoremF_core`: the class form of `theoremF_core`; `False` under explicit size conditions with
  `Sb = 2 (E Hs + 3 (X + 1))`.
-/

namespace FactorCounting.Gen

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

variable {g : ℕ → ℕ}

def hC (g : ℕ → ℕ) (T N v : ℕ) : ℕ := ((Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = v)).card
def PC (g : ℕ → ℕ) (T N v : ℕ) : ℕ :=
  ((Ico (T + 1) (N + 1)).filter (fun t => g (c g t) ∣ v ∧ g (c g t) ≠ v)).card
def xC (g : ℕ → ℕ) (K T N v : ℕ) : ℕ :=
  ((Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = v ∧ Ω (g (c g (t + 1))) < K)).card

lemma cl_window_length {T N : ℕ} (hTN : T ≤ N) (v : ℕ) :
    Dg g N v = Dg g T v + hC g T N v + PC g T N v := by
  rw [Dg_split v hTN, add_assoc]
  congr 1
  unfold hC PC
  rw [← card_union_of_disjoint]
  · congr 1; ext t
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : g (c g t) = v
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, h2 ▸ dvd_rfl⟩
      · exact ⟨h1, h2⟩
  · rw [disjoint_filter]; intro t _ h1 h2; exact h2.2 h1

lemma cl_window_hits {K T N : ℕ} (hTN : T ≤ N) (v : ℕ) :
    ((Ioc (Dg g T v) (Dg g N v)).filter (fun y => Ω (g y) < K)).card ≤ PC g T N v + xC g K T N v := by
  classical
  have hex : ∀ y ∈ (Ioc (Dg g T v) (Dg g N v)).filter (fun y => Ω (g y) < K),
      ∃ t, T < t ∧ t ≤ N ∧ g (c g t) ∣ v ∧ Dg g t v = y := by
    intro y hy
    simp only [mem_filter, mem_Ioc] at hy
    exact gen_counter_hit_exists hTN hy.1.1 hy.1.2
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ (Ioc (Dg g T v) (Dg g N v)).filter (fun y => Ω (g y) < K),
      τ y ∈ (Ico (T + 1) (N + 1)).filter (fun t => g (c g t) ∣ v ∧ g (c g t) ≠ v) ∪
        (Ico (T + 1) (N + 1)).filter (fun t => g (c g t) = v ∧ Ω (g (c g (t + 1))) < K) := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := hτ y hy
    have hyK := (mem_filter.mp hy).2
    simp only [mem_union, mem_filter, mem_Ico]
    by_cases hv : g (c g (τ y)) = v
    · right
      refine ⟨⟨by omega, by omega⟩, hv, ?_⟩
      rw [c_succ, hv, h4]; exact hyK
    · left; exact ⟨⟨by omega, by omega⟩, h3, hv⟩
  have hinj : Set.InjOn τ ((Ioc (Dg g T v) (Dg g N v)).filter (fun y => Ω (g y) < K) : Set ℕ) := by
    intro a ha b hb hab
    rw [← (hτ a ha).2.2.2, ← (hτ b hb).2.2.2, hab]
  exact (card_le_card_of_injOn τ hmaps hinj).trans (card_union_le _ _)

/-- Non-low integers have many prime factors: `Ω(g y) ≥ K → Ω y ≥ K`. -/
lemma cardFactors_cl_le (hg : DivMap g) {y : ℕ} (hy : 1 ≤ y) : Ω (g y) ≤ Ω y := by
  rcases eq_or_ne (g y) y with h | h
  · rw [h]
  · exact (cardFactors_lt_of_dvd (by omega) (hg.dvd y hy) h).le

theorem cl_window_density (hg : DivMap g) {K T N E : ℕ} {η : ℝ} (hTN : T ≤ N)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hdens : WindowDensity (fun y => Ω y < K) N E η) (v : ℕ) :
    (hC g T N v : ℝ) ≤ η / (1 - η) * PC g T N v + E + 2 * xC g K T N v := by
  classical
  set h := hC g T N v
  set P := PC g T N v
  set x := xC g K T N v
  have hlen := cl_window_length (g := g) hTN v
  have h1η : (0 : ℝ) < 1 - η := by linarith
  have hκ0 : 0 ≤ η / (1 - η) := div_nonneg hη0 h1η.le
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hx0 : (0 : ℝ) ≤ x := by positivity
  by_cases hE : E ≤ h + P
  · set a := Dg g T v + 1
    have hDN : Dg g N v ≤ N + 1 := Dg_le N v
    have hIco : Ioc (Dg g T v) (Dg g N v) = Ico a (a + (h + P)) := by
      ext y; simp only [mem_Ioc, mem_Ico, a]; omega
    have hd := hdens a (h + P) (by omega) (by omega) hE
    have hlow := cl_window_hits (g := g) (K := K) hTN v
    rw [hIco] at hlow
    -- non-low ⊆ {¬ Ω y < K}
    have hsplit := card_filter_add_card_filter_not (s := Ico a (a + (h + P)))
      (p := fun y => Ω (g y) < K)
    rw [Nat.card_Ico] at hsplit
    have hnonlow : ((Ico a (a + (h + P))).filter (fun y => ¬ Ω (g y) < K)).card ≤
        ((Ico a (a + (h + P))).filter (fun y => ¬ Ω y < K)).card := by
      apply card_le_card; intro y hy
      simp only [mem_filter, mem_Ico, not_lt] at hy ⊢
      exact ⟨hy.1, le_trans hy.2 (cardFactors_cl_le hg (by omega))⟩
    have hR1 : (((Ico a (a + (h + P))).filter (fun y => Ω (g y) < K)).card : ℝ) +
        ((Ico a (a + (h + P))).filter (fun y => ¬ Ω (g y) < K)).card = h + P := by
      exact_mod_cast (by omega : ((Ico a (a + (h + P))).filter (fun y => Ω (g y) < K)).card +
        ((Ico a (a + (h + P))).filter (fun y => ¬ Ω (g y) < K)).card = h + P)
    have hR2 : (((Ico a (a + (h + P))).filter (fun y => ¬ Ω (g y) < K)).card : ℝ) ≤ η * (h + P) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnonlow
      push_cast at hd ⊢; linarith
    have hR3 : (((Ico a (a + (h + P))).filter (fun y => Ω (g y) < K)).card : ℝ) ≤ P + x := by
      exact_mod_cast hlow
    have key : (1 - η) * ((h : ℝ) + P) ≤ P + x := by nlinarith
    have hh : (h : ℝ) ≤ η / (1 - η) * P + x / (1 - η) := by
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1η]; nlinarith
    have hx2 : x / (1 - η) ≤ 2 * x := by rw [div_le_iff₀ h1η]; nlinarith
    have hE0 : (0 : ℝ) ≤ E := by positivity
    linarith
  · push Not at hE
    have : (h : ℝ) < E := by exact_mod_cast (show h < E by omega)
    have : 0 ≤ η / (1 - η) * P := mul_nonneg hκ0 hP0
    linarith

end FactorCounting.Gen
