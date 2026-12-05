import FactorCounting.Counter
import FactorCounting.NT.SmallDivisor

/-!
# L6: the window counter-visit inequality (notes/04 §28 L6), unconditional

Window `(T, N]` (as `Finset.Ico (T+1) (N+1)`), value `v ≥ 2`, any predicate `Φ`.
* `winH T N v`  = #{t ∈ (T, N] : F t = v}
* `winP T N v`  = #{t ∈ (T, N] : F t ∣ v, 1 < F t < v}
* `winX Φ T N v` = #{t ∈ (T, N] : F t = v ∧ Φ (F (t+1))}
* `occ_eq_add_winH`, `winP_eq_sum`: `occ N v = occ T v + winH`, `winP = Σ_{e ∣ v, 1<e<v} winH e`.
* `sum_winX_le`: `Σ_v winX ≤ #{t ∈ (T,N] : Φ (F (t+1))}`.
* `windowDensity_of_smallDiv`: L5 glue — `Σ_{smallDiv D j} 1/d ≤ R`, `R + D/E ≤ η` ⇒ `WindowDensity`.
* `window_length`: `D N v = D T v + winH + winP` (for `1 ≤ T ≤ N`).
* `window_hits`: #{y ∈ (D T v, D N v] : Φ y} ≤ winP + winX.
* `window_density`: if every interval `[a, a+H) ⊆ [1, N+2)` with `E ≤ H` contains at most `η H`
  integers outside `Φ`, and `0 ≤ η ≤ 1/2`, then `winH ≤ η/(1-η) · winP + E + 2 winX`.
-/

namespace FactorCounting

section Window

variable (Φ : ℕ → Prop) [DecidablePred Φ]

/-- Occurrences of `v` in the window `(T, N]`. -/
def winH (T N v : ℕ) : ℕ := ((Finset.Ico (T + 1) (N + 1)).filter (fun t => F t = v)).card

/-- Occurrences in `(T, N]` of proper divisors `> 1` of `v`. -/
def winP (T N v : ℕ) : ℕ :=
  ((Finset.Ico (T + 1) (N + 1)).filter (fun t => F t ∣ v ∧ 1 < F t ∧ F t < v)).card

/-- Occurrences of `v` in `(T, N]` whose successor lies in `Φ` ("exceptional own visits"). -/
def winX (T N v : ℕ) : ℕ :=
  ((Finset.Ico (T + 1) (N + 1)).filter (fun t => F t = v ∧ Φ (F (t + 1)))).card

/-- In the window, a divisor event of `v ≥ 2` is either `v` itself or a proper divisor `> 1`. -/
lemma window_divisor_split {T N v : ℕ} (hT : 1 ≤ T) (hv : 2 ≤ v) :
    (Finset.Ico (T + 1) (N + 1)).filter (fun t => F t ∣ v) =
      (Finset.Ico (T + 1) (N + 1)).filter (fun t => F t = v) ∪
      (Finset.Ico (T + 1) (N + 1)).filter (fun t => F t ∣ v ∧ 1 < F t ∧ F t < v) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
  constructor
  · rintro ⟨ht, hd⟩
    have h2 : 2 ≤ F t := two_le_F (by omega)
    have hle : F t ≤ v := Nat.le_of_dvd (by omega) hd
    rcases eq_or_lt_of_le hle with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, hd, by omega, h⟩
  · rintro (⟨ht, h⟩ | ⟨ht, hd, -⟩)
    · exact ⟨ht, h ▸ dvd_refl _⟩
    · exact ⟨ht, hd⟩

theorem window_length {T N v : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) (hv : 2 ≤ v) :
    D N v = D T v + winH T N v + winP T N v := by
  rw [D_split v hTN, window_divisor_split hT hv, Finset.card_union_of_disjoint]
  · unfold winH winP; ring
  · rw [Finset.disjoint_filter]
    intro t _ h1 h2
    omega

/-- The core counting inequality of L6. -/
theorem window_hits {T N v : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) (hv : 2 ≤ v) :
    ((Finset.Ioc (D T v) (D N v)).filter Φ).card ≤ winP T N v + winX Φ T N v := by
  classical
  set W := Finset.Ico (T + 1) (N + 1)
  set SP := W.filter (fun t => F t ∣ v ∧ 1 < F t ∧ F t < v)
  set SX := W.filter (fun t => F t = v ∧ Φ (F (t + 1)))
  have hsub : (Finset.Ioc (D T v) (D N v)).filter Φ ⊆ (SP ∪ SX).image (fun t => D t v) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hy
    obtain ⟨⟨hy1, hy2⟩, hΦ⟩ := hy
    obtain ⟨t, hTt, htN, hdv, hDt⟩ := counter_hit_exists hTN hy1 hy2
    rw [Finset.mem_image]
    refine ⟨t, ?_, hDt⟩
    have htW : t ∈ W := by simp only [W, Finset.mem_Ico]; omega
    have h2 : 2 ≤ F t := two_le_F (by omega)
    have hle : F t ≤ v := Nat.le_of_dvd (by omega) hdv
    rw [Finset.mem_union]
    rcases eq_or_lt_of_le hle with h | h
    · right
      simp only [SX, Finset.mem_filter]
      refine ⟨htW, h, ?_⟩
      rw [counter_hit_value h, hDt]; exact hΦ
    · left
      simp only [SP, Finset.mem_filter]
      exact ⟨htW, hdv, by omega, h⟩
  calc ((Finset.Ioc (D T v) (D N v)).filter Φ).card
      ≤ ((SP ∪ SX).image (fun t => D t v)).card := Finset.card_le_card hsub
    _ ≤ (SP ∪ SX).card := Finset.card_image_le
    _ ≤ SP.card + SX.card := Finset.card_union_le _ _
    _ = winP T N v + winX Φ T N v := rfl

/-- Number of integers in `(D T v, D N v]` outside `Φ` plus those in `Φ` is the window length. -/
lemma window_card_split {T N v : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) (hv : 2 ≤ v) :
    ((Finset.Ioc (D T v) (D N v)).filter Φ).card +
      ((Finset.Ioc (D T v) (D N v)).filter (fun y => ¬ Φ y)).card = winH T N v + winP T N v := by
  rw [Finset.card_filter_add_card_filter_not, Nat.card_Ioc, window_length hT hTN hv]
  omega

/-- Density hypothesis on `[1, N+2)`: every interval `[a, a+H)` with `1 ≤ a`, `a + H ≤ N + 2`,
`E ≤ H` contains at most `η H` integers outside `Φ`. -/
def WindowDensity (N E : ℕ) (η : ℝ) : Prop :=
  ∀ a H : ℕ, 1 ≤ a → a + H ≤ N + 2 → E ≤ H →
    (((Finset.Ico a (a + H)).filter (fun y => ¬ Φ y)).card : ℝ) ≤ η * H

/-- L6 with the density lemma: `h ≤ η/(1-η)·P + E + 2x` for `0 ≤ η ≤ 1/2`. -/
theorem window_density {T N v E : ℕ} {η : ℝ} (hT : 1 ≤ T) (hTN : T ≤ N) (hv : 2 ≤ v)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hdens : WindowDensity Φ N E η) :
    (winH T N v : ℝ) ≤ η / (1 - η) * winP T N v + E + 2 * winX Φ T N v := by
  set h := winH T N v
  set P := winP T N v
  set x := winX Φ T N v
  have hhits := window_hits Φ hT hTN hv
  have hsplit := window_card_split Φ hT hTN hv
  have h1η : 0 < 1 - η := by linarith
  have hκ : 0 ≤ η / (1 - η) := div_nonneg hη0 h1η.le
  by_cases hE : E ≤ h + P
  · -- long window: apply the density hypothesis to [D T v + 1, D T v + 1 + (h + P))
    have hIoc : Finset.Ioc (D T v) (D N v) = Finset.Ico (D T v + 1) (D T v + 1 + (h + P)) := by
      ext y; simp only [Finset.mem_Ioc, Finset.mem_Ico]
      have := window_length hT hTN hv; omega
    have hDle : D N v ≤ N + 1 := D_le N v
    have hlen := window_length hT hTN hv
    have hd := hdens (D T v + 1) (h + P) (by omega) (by omega) hE
    rw [← hIoc] at hd
    -- #Φ = (h+P) - #¬Φ ≥ (1-η)(h+P), and #Φ ≤ P + x
    have hnot : (((Finset.Ioc (D T v) (D N v)).filter (fun y => ¬ Φ y)).card : ℝ) =
        (h + P : ℝ) - ((Finset.Ioc (D T v) (D N v)).filter Φ).card := by
      have : (((Finset.Ioc (D T v) (D N v)).filter Φ).card : ℝ) +
          ((Finset.Ioc (D T v) (D N v)).filter (fun y => ¬ Φ y)).card = h + P := by
        exact_mod_cast hsplit
      linarith
    have hhitsR : (((Finset.Ioc (D T v) (D N v)).filter Φ).card : ℝ) ≤ P + x := by
      exact_mod_cast hhits
    push_cast at hd
    rw [hnot] at hd
    -- (1-η)(h+P) ≤ P + x  ⇒  h ≤ η/(1-η) P + x/(1-η) ≤ κP + 2x
    have key : (1 - η) * h ≤ η * P + x := by nlinarith
    have hx0 : (0 : ℝ) ≤ x := by positivity
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have hE0 : (0 : ℝ) ≤ E := by positivity
    have : (h : ℝ) ≤ η / (1 - η) * P + x / (1 - η) := by
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1η]; linarith
    have hx2 : x / (1 - η) ≤ 2 * x := by
      rw [div_le_iff₀ h1η]; nlinarith
    linarith
  · -- short window: h < E
    push Not at hE
    have hhE : (h : ℝ) ≤ E := by exact_mod_cast (by omega : h ≤ E)
    have hx0 : (0 : ℝ) ≤ x := by positivity
    have : 0 ≤ η / (1 - η) * P := mul_nonneg hκ (by positivity)
    linarith

/-- Each exceptional successor time has a unique predecessor, so `Σ_v winX ≤ #exceptional times`. -/
theorem sum_winX_le {T N : ℕ} (V : Finset ℕ) :
    ∑ v ∈ V, winX Φ T N v ≤ ((Finset.Ico (T + 1) (N + 1)).filter (fun t => Φ (F (t + 1)))).card := by
  classical
  unfold winX
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro t ht
    simp only [Finset.mem_biUnion, Finset.mem_filter] at ht ⊢
    obtain ⟨_, _, htW, _, hΦ⟩ := ht
    exact ⟨htW, hΦ⟩
  · intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_filter]
    intro t _ h1 h2
    exact hvw (h1.1.symm.trans h2.1)

/-- `occ N v = occ T v + winH T N v`. -/
lemma occ_eq_add_winH {T N : ℕ} (v : ℕ) (hTN : T ≤ N) : occ N v = occ T v + winH T N v :=
  occ_split v hTN

/-- `winP` is the sum of window occurrences of the proper divisors `> 1`. -/
lemma winP_eq_sum {T N v : ℕ} (hv : v ≠ 0) :
    winP T N v = ∑ e ∈ v.divisors.filter (fun e => 1 < e ∧ e < v), winH T N e := by
  unfold winP winH
  rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := v.divisors.filter (fun e => 1 < e ∧ e < v))]
  · apply Finset.sum_congr rfl
    intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    congr 1
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨ht, -⟩, h⟩; exact ⟨ht, h⟩
    · rintro ⟨ht, h⟩; exact ⟨⟨ht, h ▸ he.1.1, h ▸ he.2.1, h ▸ he.2.2⟩, h⟩
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
    obtain ⟨_, hd, h1, h2⟩ := ht
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hd, hv⟩, h1, h2⟩

end Window

open scoped ArithmeticFunction.Omega in
/-- Glue L5 → L6: the small-divisor count gives the window density for `Φ = (Ω · < K)`. -/
theorem windowDensity_of_smallDiv {N E K j D : ℕ} {R η : ℝ} (hK : 1 ≤ K) (hjK : j ≤ K)
    (hD : (N + 1) ^ j ≤ D ^ K) (hR : ∑ d ∈ smallDiv D j, (1 / (d : ℝ)) ≤ R) (hE : 1 ≤ E)
    (hη : R + D / E ≤ η) :
    WindowDensity (fun y => Ω y < K) N E η := by
  intro a H ha haH hEH
  have hfil : (Finset.Ico a (a + H)).filter (fun y => ¬ (Ω y < K)) =
      (Finset.Ico a (a + H)).filter (fun y => K ≤ Ω y) := by
    ext y; simp only [Finset.mem_filter, not_lt]
  rw [hfil]
  have h := card_bigOmega_le_real ha haH hK hjK hD
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  have hHE : (E : ℝ) ≤ H := by exact_mod_cast hEH
  have hH0 : (0 : ℝ) ≤ H := le_trans hE0.le hHE
  have hDE : (D : ℝ) ≤ H * (D / E) := by
    rw [mul_div_assoc', le_div_iff₀ hE0]
    have : (0 : ℝ) ≤ D := by positivity
    nlinarith
  calc _ ≤ H * ∑ d ∈ smallDiv D j, (1 / (d : ℝ)) + D := h
    _ ≤ H * R + H * (D / E) := by gcongr
    _ = H * (R + D / E) := by ring
    _ ≤ H * η := by gcongr
    _ = η * H := by ring

end FactorCounting
