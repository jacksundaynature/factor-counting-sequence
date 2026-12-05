import FactorCounting.Tree.Sweep

/-!
# Theorem T2 (notes/05 §11.2): in the tree world every positive integer occurs

Epoch parameters `Ua, e, f` with `Ub = Ua + 2^e`, `Uc = Ub + 2^f = 2 Ua`, `f ∈ {e, e+1}`, `1 ≤ f`
(notation of §11.2: `Ua = U_{k-2}`, `Ub = U_{k-1}`, `Uc = U_k`, `d_{k-1} = 2^e`, `d_k = 2^f`).

`EpochInv Ua e f τ` is the invariant `I_k` at the time `τ = τ_k` (counts include the term at `τ`):
(a) the values up to `τ` are exactly `[1, Uc]`; (b) `T τ = Ub + 1`, `cnt (Ub+1) = Ub + 1`,
`cnt w = Ub` on `(Ub+1, Uc)`, `cnt Uc = Ub + 1`; (c) `cnt Ua = Ub`, `cnt Ub = Uc`,
`cnt (Ua + r) = Ub + 2^(log₂ r + 1) - 1` for `1 ≤ r < 2^e`.

`epoch_step`: `EpochInv Ua e f τ → ∃ τ' > τ, EpochInv Ub f (e+1) τ'` (sweep, then the B-passes,
each a `zigzag`). `epoch_base`: `EpochInv 12 2 3 114` (kernel computation).
`every_value_occurs`: every positive integer is a term.
-/

namespace FactorCounting.Tree

open Finset

/-! ### Arithmetic of `2^(log₂ ·)` -/

lemma two_pow_log_le {j : ℕ} (hj : 1 ≤ j) : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)

lemma lt_two_pow_log_succ (j : ℕ) : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j

/-- If `2^(log j) ≤ r` then `j ≤ 2^(log r + 1) - 1`. -/
lemma le_X_of_ge {j r : ℕ} (hr : 2 ^ Nat.log 2 j ≤ r) : j ≤ 2 ^ (Nat.log 2 r + 1) - 1 := by
  have h1 : Nat.log 2 j ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by norm_num) hr
  have h2 := lt_two_pow_log_succ j
  have h3 : 2 ^ (Nat.log 2 j + 1) ≤ 2 ^ (Nat.log 2 r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- If `1 ≤ r < 2^(log j)` then `2^(log r + 1) - 1 ≤ j - 1`. -/
lemma X_le_of_lt {j r : ℕ} (hj : 1 ≤ j) (hr1 : 1 ≤ r) (hr : r < 2 ^ Nat.log 2 j) :
    2 ^ (Nat.log 2 r + 1) - 1 ≤ j - 1 := by
  have h1 : Nat.log 2 r < Nat.log 2 j := Nat.log_lt_of_lt_pow (by omega) hr
  have h2 : 2 ^ (Nat.log 2 r + 1) ≤ 2 ^ Nat.log 2 j := Nat.pow_le_pow_right (by norm_num) h1
  have h3 := two_pow_log_le hj
  omega

/-- `r < 2^(e+1)` gives `2^(log r + 1) - 1 ≤ 2^(e+1) - 1`. -/
lemma X_le_pow {r e : ℕ} (hr1 : 1 ≤ r) (hr : r < 2 ^ (e + 1)) : 2 ^ (Nat.log 2 r + 1) - 1 ≤ 2 ^ (e + 1) - 1 := by
  have h1 : Nat.log 2 r < e + 1 := Nat.log_lt_of_lt_pow (by omega) hr
  have h2 : 2 ^ (Nat.log 2 r + 1) ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) h1
  omega

/-- `1 ≤ j < 2^(e+1)` gives `2^(log j) ≤ 2^e`. -/
lemma pow_log_le_of_lt {j e : ℕ} (hj : 1 ≤ j) (h : j < 2 ^ (e + 1)) : 2 ^ Nat.log 2 j ≤ 2 ^ e := by
  have : Nat.log 2 j < e + 1 := Nat.log_lt_of_lt_pow (by omega) h
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `2^(log (j/2) + 1) = 2^(log j)` for `j ≥ 2`. -/
lemma pow_log_half {j : ℕ} (hj : 2 ≤ j) : 2 ^ (Nat.log 2 (j / 2) + 1) = 2 ^ Nat.log 2 j := by
  rw [Nat.log_div_base]
  have : 1 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) (by simpa using hj)
  congr 1; omega

/-! ### Counter facts -/

lemma anc_iff_eq_or_half {x y : ℕ} (hy : 1 ≤ y) : anc x y ↔ x = y ∨ anc x (y / 2) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := anc_iff.mp h
    rcases j with _ | j
    · left; simpa using hj
    · right
      exact anc_iff.mpr ⟨j, by rw [hj, pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]⟩
  · rintro (rfl | h)
    · exact anc_self _
    · exact anc_of_anc_half h

/-- `cnt n y = tocc n y + cnt n (y / 2)` for `y ≥ 1`. -/
lemma cnt_eq_tocc_add_half {n y : ℕ} (hy : 1 ≤ y) : cnt n y = tocc n y + cnt n (y / 2) := by
  unfold cnt tocc
  rw [← card_union_of_disjoint]
  · congr 1; ext j
    simp only [mem_filter, mem_union]
    rw [anc_iff_eq_or_half hy]; tauto
  · rw [disjoint_filter]
    intro j _ h1 h2
    have := anc_le h2; rw [h1] at this; omega

/-- A value not yet seen: `tocc n y = 0` if every term up to `n` is `< y`. -/
lemma tocc_zero {n y : ℕ} (h : ∀ j ≤ n, T j < y) : tocc n y = 0 := by
  unfold tocc
  rw [card_eq_zero, filter_eq_empty_iff]
  intro j hj hTj; have := h j (by simp at hj; omega); omega

/-- `tocc n y = 1` if `T n = y` and every earlier term is `< y`. -/
lemma tocc_one {n y : ℕ} (hn : T n = y) (h : ∀ j < n, T j < y) : tocc n y = 1 := by
  unfold tocc
  rw [card_eq_one]
  refine ⟨n, ?_⟩
  ext j; simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne; have := h j (by omega); omega
  · rintro rfl; exact ⟨by omega, hn⟩

/-- Counts of values below `L` are frozen while every term is `≥ L`. -/
lemma cnt_frozen {a b y L : ℕ} (hab : a ≤ b) (hy : y < L) (h : ∀ j, a < j → j ≤ b → L ≤ T j) :
    cnt b y = cnt a y := by
  rw [cnt_split y hab]
  have : (Ico (a + 1) (b + 1)).filter (fun j => anc (T j) y) = ∅ := by
    rw [filter_eq_empty_iff]
    intro j hj ha
    simp only [mem_Ico] at hj
    have := anc_le ha; have := h j (by omega) (by omega); omega
  rw [this]; simp

/-! ### The invariant -/

/-- Epoch parameters. -/
def EpochPar (Ua Ub Uc e f : ℕ) : Prop :=
  Ub = Ua + 2 ^ e ∧ Uc = Ub + 2 ^ f ∧ Uc = 2 * Ua ∧ (f = e ∨ f = e + 1) ∧ 1 ≤ f

/-- The invariant `I_k` at time `τ`. -/
def EpochInv (Ua Ub Uc e τ : ℕ) : Prop :=
  (∀ y, 1 ≤ y → y ≤ Uc → ∃ j ≤ τ, T j = y) ∧ (∀ j ≤ τ, T j ≤ Uc) ∧
  T τ = Ub + 1 ∧ cnt τ (Ub + 1) = Ub + 1 ∧ (∀ w, Ub + 1 < w → w < Uc → cnt τ w = Ub) ∧
  cnt τ Uc = Ub + 1 ∧
  cnt τ Ua = Ub ∧ cnt τ Ub = Uc ∧
  (∀ r, 1 ≤ r → r < 2 ^ e → cnt τ (Ua + r) = Ub + 2 ^ (Nat.log 2 r + 1) - 1)

/-- State during the B-passes (`v = Uc + j`, time `ρ`). -/
def BInv (Ub Uc τ j ρ : ℕ) : Prop :=
  T ρ = Uc + j ∧ cnt ρ (Uc + j) = cnt τ ((Uc + j) / 2) + 1 ∧
  (∀ w, Ub + 1 ≤ w → w < Uc → cnt ρ w = Uc + min (j - 1) (2 ^ (Nat.log 2 (w - Ub) + 1) - 1)) ∧
  cnt ρ Uc = Uc + j ∧
  (∀ v', Uc < v' → v' < Uc + j → cnt ρ v' = Uc) ∧
  (∀ y, y < Ub + 1 → cnt ρ y = cnt τ y) ∧
  (∀ i ≤ ρ, T i ≤ Uc + j) ∧
  (∀ y, 1 ≤ y → y ≤ Uc + j → ∃ i ≤ ρ, T i = y) ∧
  (∀ i, τ < i → i ≤ ρ → Ub + 1 ≤ T i) ∧ τ < ρ

theorem B_start {Ua Ub Uc e f τ : ℕ} (hP : EpochPar Ua Ub Uc e f) (hI : EpochInv Ua Ub Uc e τ) :
    ∃ ρ, BInv Ub Uc τ 1 ρ := by
  obtain ⟨hUb, hUc', hpar, -, hf⟩ := hP
  obtain ⟨ha1, ha2, hb0, hb1, hb2, hb3, hc1, hc2, hc3⟩ := hI
  have hf2 : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have he1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hHi : 2 * Ub ≤ 2 * (Ub + 1 - 1) := by omega
  have hUc : Uc < 2 * Ub := by omega
  have hS : SweepInv (Ub + 1) (2 * Ub) Uc τ (Ub + 1) τ :=
    ⟨hb0, hb1, fun w h1 h2 => by rw [hb2 w h1 h2]; omega, hb3, fun w h1 h2 => by omega,
      fun y _ => rfl, fun j h1 h2 => by omega, le_rfl⟩
  obtain ⟨ρ, hT, hT1, hcU, hreg, hfr, hterms, hτρ⟩ := sweep hHi hUc (by omega) hS
  have hL1 : Ub + 1 ≤ T (ρ + 1) := by rw [hT1]; omega
  have c1 : ∀ y, y ≤ 2 * Ub → y ≠ Uc + 1 → cnt (ρ + 1) y = cnt ρ y := fun y hy hne =>
    cnt_succ_window hHi hL1 hy (by rw [hT1]; exact Ne.symm hne)
  have hall : ∀ i ≤ ρ, T i ≤ Uc := by
    intro i hi
    rcases le_or_gt i τ with h | h
    · exact ha2 i h
    · exact (hterms i h hi).2
  have hfrz : ∀ y, y < Ub + 1 → cnt ρ y = cnt τ y := fun y hy =>
    hfr y (fun x hx _ ha => by have := anc_le ha; omega)
  refine ⟨ρ + 1, hT1, ?_, ?_, ?_, fun v' h1 h2 => by omega, ?_, ?_, ?_, ?_, by omega⟩
  · rw [cnt_eq_tocc_add_half (by omega), tocc_one hT1 (fun i hi => by have := hall i (by omega); omega),
      cnt_succ_of_not (by rw [hT1]; intro ha; have := anc_le ha; omega)]
    have hhalf : (Uc + 1) / 2 < Ub + 1 := by omega
    rw [hfrz _ hhalf]; omega
  · intro w h1 h2
    rw [c1 w (by omega) (by omega), hreg w h1 h2]; simp
  · rw [c1 Uc (by omega) (by omega), hcU]
  · intro y hy
    rw [cnt_succ_of_not (by rw [hT1]; intro ha; have := anc_le ha; omega), hfrz y hy]
  · intro i hi
    rcases (show i ≤ ρ ∨ i = ρ + 1 by omega) with h | rfl
    · have := hall i h; omega
    · rw [hT1]
  · intro y h1 h2
    rcases (show y ≤ Uc ∨ y = Uc + 1 by omega) with h | rfl
    · obtain ⟨i, hi, hTi⟩ := ha1 y h1 h
      exact ⟨i, by omega, hTi⟩
    · exact ⟨ρ + 1, le_rfl, hT1⟩
  · intro i h1 h2
    rcases (show i ≤ ρ ∨ i = ρ + 1 by omega) with h | rfl
    · exact (hterms i h1 h).1
    · rw [hT1]; omega

/-- The first count of the `j`-th new value: `ℓ_j = Ub + 2^(log₂ j)`. -/
lemma ell_eq {Ua Ub Uc e f τ j : ℕ} (hP : EpochPar Ua Ub Uc e f) (hI : EpochInv Ua Ub Uc e τ)
    (hj1 : 1 ≤ j) (hj : j < 2 ^ (e + 1)) : cnt τ ((Uc + j) / 2) + 1 = Ub + 2 ^ Nat.log 2 j := by
  obtain ⟨hUb, hUc', hpar, -, -⟩ := hP
  obtain ⟨-, -, -, -, -, -, hc1, -, hc3⟩ := hI
  have hdiv : (Uc + j) / 2 = Ua + j / 2 := by omega
  rw [hdiv]
  rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj2
  · simp [hc1]
  · have hr1 : 1 ≤ j / 2 := by omega
    have hr2 : j / 2 < 2 ^ e := by rw [pow_succ] at hj; omega
    rw [hc3 (j / 2) hr1 hr2, pow_log_half hj2]
    have : 1 ≤ 2 ^ (Nat.log 2 (j / 2) + 1) := Nat.one_le_two_pow
    rw [pow_log_half hj2] at this
    omega

theorem B_step {Ua Ub Uc e f τ j ρ : ℕ} (hP : EpochPar Ua Ub Uc e f) (hI : EpochInv Ua Ub Uc e τ)
    (hj1 : 1 ≤ j) (hj : j < 2 ^ (e + 1)) (hB : BInv Ub Uc τ j ρ) : ∃ ρ', BInv Ub Uc τ (j + 1) ρ' := by
  have hℓ := ell_eq hP hI hj1 hj
  obtain ⟨hUb, hUc', hpar, hfe, hf⟩ := hP
  obtain ⟨hT, hcv, hreg, hcU, hold, hfrz, hle, hseen, hterms, hτρ⟩ := hB
  set v := Uc + j
  set ℓ := Ub + 2 ^ Nat.log 2 j
  have hpl := pow_log_le_of_lt hj1 hj
  have hfe' : 2 ^ e ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hj2 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
  have hlog1 : 1 ≤ 2 ^ Nat.log 2 j := Nat.one_le_two_pow
  have hHi : 2 * Ub ≤ 2 * (Ub + 1 - 1) := by omega
  -- zigzag with hub v over [ℓ, Uc]
  obtain ⟨zT, zT2, zh, zreg, zU, zfr, zterms⟩ := zigzag (L := Ub + 1) (Hi := 2 * Ub) (h := v) (a := ℓ)
    (U := Uc) (τ := ρ) hHi (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) hT
    (by rw [hcv]; omega)
    (fun w h1 h2 => by
      rw [hreg w (by omega) h2]
      have hX : j ≤ 2 ^ (Nat.log 2 (w - Ub) + 1) - 1 := le_X_of_ge (by omega)
      rw [min_eq_left (by omega)]; omega)
    hcU
  set ρ' := ρ + 2 * (Uc - ℓ) + 1
  have hT2 : T (ρ' + 1) = v + 1 := by rw [show ρ' + 1 = ρ + 2 * (Uc - ℓ) + 2 by omega]; exact zT2
  have hL2 : Ub + 1 ≤ T (ρ' + 1) := by rw [hT2]; omega
  have c2 : ∀ y, y ≤ 2 * Ub → y ≠ v + 1 → cnt (ρ' + 1) y = cnt ρ' y := fun y hy hne =>
    cnt_succ_window hHi hL2 hy (by rw [hT2]; exact Ne.symm hne)
  have hzt : ∀ i, ρ < i → i ≤ ρ' → Ub + 1 ≤ T i ∧ T i ≤ v := by
    intro i h1 h2
    rcases zterms i h1 h2 with h' | h'
    · rw [h']; omega
    · omega
  have hall : ∀ i ≤ ρ', T i ≤ v := by
    intro i hi
    rcases le_or_gt i ρ with h | h
    · exact hle i h
    · exact (hzt i h hi).2
  have hlowfr : ∀ y, y < Ub + 1 → cnt (ρ' + 1) y = cnt τ y := by
    intro y hy
    rw [cnt_frozen (a := ρ) (by omega) hy (fun i h1 h2 => by
      rcases (show i ≤ ρ' ∨ i = ρ' + 1 by omega) with h | rfl
      · exact (hzt i h1 h).1
      · exact hL2), hfrz y hy]
  have hv1 : v + 1 = Uc + (j + 1) := by omega
  refine ⟨ρ' + 1, by rw [hT2]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [← hv1, cnt_eq_tocc_add_half (by omega), tocc_one hT2 (fun i hi => by have := hall i (by omega); omega),
      hlowfr _ (by omega)]
    omega
  · intro w h1 h2
    rw [c2 w (by omega) (by omega)]
    by_cases hw : ℓ ≤ w
    · rw [zreg w hw h2]
      have hX : j ≤ 2 ^ (Nat.log 2 (w - Ub) + 1) - 1 := le_X_of_ge (by omega)
      rw [min_eq_left (by omega)]; omega
    · rw [zfr w (fun ha => by have := window_anc hHi (by omega) (by omega) ha; omega)
        (fun x hx1 hx2 ha => by have := window_anc hHi (by omega) (by omega) ha; omega),
        hreg w h1 h2]
      have hX := X_le_of_lt (r := w - Ub) hj1 (by omega) (by omega)
      rw [min_eq_right (by omega), min_eq_right (by omega)]
  · rw [c2 Uc (by omega) (by omega), zU]; omega
  · intro v' h1 h2
    rw [c2 v' (by omega) (by omega)]
    by_cases hv' : v' = v
    · rw [hv', zh]
    · rw [zfr v' (fun ha => hv' (window_anc hHi (by omega) (by omega) ha).symm)
        (fun x hx1 hx2 ha => by have := window_anc hHi (by omega) (by omega) ha; omega),
        hold v' h1 (by omega)]
  · exact hlowfr
  · intro i hi
    rcases (show i ≤ ρ' ∨ i = ρ' + 1 by omega) with h | rfl
    · have := hall i h; omega
    · rw [hT2]; omega
  · intro y h1 h2
    rcases (show y ≤ v ∨ y = v + 1 by omega) with h | rfl
    · obtain ⟨i, hi, hTi⟩ := hseen y h1 h
      exact ⟨i, by omega, hTi⟩
    · exact ⟨ρ' + 1, le_rfl, hT2⟩
  · intro i h1 h2
    rcases (show i ≤ ρ ∨ (ρ < i ∧ i ≤ ρ') ∨ i = ρ' + 1 by omega) with h | h | rfl
    · exact hterms i h1 h
    · exact (hzt i h.1 h.2).1
    · exact hL2

theorem B_final {Ua Ub Uc e f τ ρ : ℕ} (hP : EpochPar Ua Ub Uc e f) (hI : EpochInv Ua Ub Uc e τ)
    (hB : BInv Ub Uc τ (2 ^ (e + 1)) ρ) :
    EpochPar Ub Uc (2 * Ub) f (e + 1) ∧ EpochInv Ub Uc (2 * Ub) f (ρ + 1) := by
  obtain ⟨hUb, hUc', hpar, hfe, hf⟩ := hP
  obtain ⟨-, -, -, -, -, -, hc1, hc2, -⟩ := hI
  obtain ⟨hT, hcv, hreg, hcU, hold, hfrz, hle, hseen, hterms, hτρ⟩ := hB
  have hJ2 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
  have he1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hfe' : 2 ^ f ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  have hv : Uc + 2 ^ (e + 1) = 2 * Ub := by omega
  have hUa : Ua = 2 ^ e + 2 ^ f := by omega
  have hUbUc : Ub < Uc := by omega
  have hfUb : 2 ^ f ≤ Ub := by omega
  have hHi : 2 * Ub ≤ 2 * (Ub + 1 - 1) := by omega
  rw [hv] at hT hcv hcU hle hseen hold
  have hcv' : cnt ρ (2 * Ub) = Uc + 1 := by
    rw [hcv, show 2 * Ub / 2 = Ub by omega, hc2]
  have hT1 : T (ρ + 1) = Uc + 1 := by rw [T_succ, hT, hcv']
  have hL1 : Ub + 1 ≤ T (ρ + 1) := by rw [hT1]; exact Nat.succ_le_succ hUbUc.le
  have c1 : ∀ y, y ≤ 2 * Ub → y ≠ Uc + 1 → cnt (ρ + 1) y = cnt ρ y := fun y hy hne =>
    cnt_succ_window hHi hL1 hy (by rw [hT1]; exact Ne.symm hne)
  have hpar' : e + 1 = f ∨ e + 1 = f + 1 := by
    rcases hfe with h | h
    · right; omega
    · left; omega
  refine ⟨⟨hUc', hv.symm, rfl, hpar', by omega⟩, ?_, ?_, hT1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y h1 h2; obtain ⟨i, hi, hTi⟩ := hseen y h1 h2; exact ⟨i, by omega, hTi⟩
  · intro i hi
    rcases (show i ≤ ρ ∨ i = ρ + 1 by omega) with h | rfl
    · exact hle i h
    · rw [hT1]; omega
  · rw [cnt_succ_of_eq hT1, hold (Uc + 1) (by omega) (by omega)]
  · intro w h1 h2; rw [c1 w (by omega) (by omega), hold w (by omega) h2]
  · rw [c1 (2 * Ub) le_rfl (by omega), hcv']
  · rw [cnt_succ_of_not (by rw [hT1]; intro ha; have := anc_le ha; omega), hfrz Ub (by omega), hc2]
  · rw [c1 Uc (by omega) (by omega), hcU]
  · intro r hr1 hr2
    have hrUc : Ub + r < Uc := by rw [hUc']; exact Nat.add_lt_add_left hr2 Ub
    have hr2Ub : Ub + r ≤ 2 * Ub := by have := hfUb; omega
    rw [c1 (Ub + r) hr2Ub (by omega), hreg (Ub + r) (by omega) hrUc,
      show Ub + r - Ub = r by omega]
    have hX := X_le_pow (e := e) hr1 (lt_of_lt_of_le hr2 hfe')
    have hX1 : 1 ≤ 2 ^ (Nat.log 2 r + 1) := Nat.one_le_two_pow
    rw [min_eq_right (by omega)]; omega

theorem epoch_step {Ua Ub Uc e f τ : ℕ} (hP : EpochPar Ua Ub Uc e f) (hI : EpochInv Ua Ub Uc e τ) :
    ∃ τ', EpochPar Ub Uc (2 * Ub) f (e + 1) ∧ EpochInv Ub Uc (2 * Ub) f τ' := by
  obtain ⟨ρ1, h1⟩ := B_start hP hI
  have hall : ∀ m, 1 + m ≤ 2 ^ (e + 1) → ∃ ρ, BInv Ub Uc τ (1 + m) ρ := by
    intro m
    induction m with
    | zero => intro _; exact ⟨ρ1, h1⟩
    | succ m ih =>
      intro hm
      obtain ⟨ρ, hρ⟩ := ih (by omega)
      obtain ⟨ρ', h'⟩ := B_step hP hI (by omega) (by omega) hρ
      exact ⟨ρ', by rw [show 1 + (m + 1) = 1 + m + 1 by omega]; exact h'⟩
  have hpos : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
  obtain ⟨ρ, hρ⟩ := hall (2 ^ (e + 1) - 1) (by omega)
  rw [show 1 + (2 ^ (e + 1) - 1) = 2 ^ (e + 1) by omega] at hρ
  exact ⟨ρ + 1, B_final hP hI hρ⟩

/-! ### Base case and conclusion -/

lemma cnt_eq_countP (n y : ℕ) : cnt n y = (preT n).countP (fun x => decide (anc x y)) := by
  rw [preT_eq_map, List.countP_map, cnt]
  exact (countP_range_eq (fun j => anc (T j) y) (n + 1)).symm

lemma mem_preT {n y : ℕ} (h : y ∈ preT n) : ∃ j ≤ n, T j = y := by
  rw [preT_eq_map, List.mem_map] at h
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨j, by simp at hj; omega, rfl⟩

lemma le_of_preT {n j B : ℕ} (h : ∀ x ∈ preT n, x ≤ B) (hj : j ≤ n) : T j ≤ B := by
  apply h; rw [preT_eq_map, List.mem_map]; exact ⟨j, by simp; omega, rfl⟩

/-- The first 115 terms. -/
def L114 : List ℕ := [1,1,2,3,3,4,4,5,4,6,5,5,6,6,7,5,7,6,8,7,7,8,8,9,7,9,8,10,8,11,8,12,9,9,10,9,11,9,12,10,10,11,10,12,11,11,12,12,13,9,13,10,13,11,13,12,14,10,14,11,14,12,15,10,15,11,15,12,16,13,13,14,13,15,13,16,14,14,15,14,16,15,15,16,16,17,13,17,14,17,15,17,16,18,14,18,15,18,16,19,14,19,15,19,16,20,16,21,16,22,16,23,16,24,17]

-- Kernel computation of the first 115 terms (`maxRecDepth` is an elaborator resource limit only).
set_option maxRecDepth 4000 in
theorem preT_114 : preT 114 = L114 := by decide

theorem epoch_base : EpochPar 12 16 24 2 3 ∧ EpochInv 12 16 24 2 114 := by
  refine ⟨⟨rfl, rfl, rfl, Or.inr rfl, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y h1 h2
    apply mem_preT
    rw [preT_114]
    interval_cases y <;> simp [L114]
  · intro j hj
    exact le_of_preT (by rw [preT_114]; decide) hj
  · show (preT 114).getLastD 1 = 17
    rw [preT_114]; decide
  · rw [cnt_eq_countP, preT_114]; decide
  · intro w h1 h2
    rw [cnt_eq_countP, preT_114]
    have : ∀ w ∈ Finset.Ioo 17 24, L114.countP (fun x => decide (anc x w)) = 16 := by decide
    exact this w (Finset.mem_Ioo.mpr ⟨h1, h2⟩)
  · rw [cnt_eq_countP, preT_114]; decide
  · rw [cnt_eq_countP, preT_114]; decide
  · rw [cnt_eq_countP, preT_114]; decide
  · intro r h1 h2
    rw [cnt_eq_countP, preT_114]
    have : ∀ r ∈ Finset.Ico 1 4,
        L114.countP (fun x => decide (anc x (12 + r))) = 16 + 2 ^ (Nat.log 2 r + 1) - 1 := by decide
    exact this r (Finset.mem_Ico.mpr ⟨h1, by simpa using h2⟩)

/-- **Theorem T2.** Every positive integer occurs in the tree world. -/
theorem every_value_occurs (y : ℕ) (hy : 1 ≤ y) : ∃ n, T n = y := by
  have hall : ∀ k, ∃ Ua Ub Uc e f τ, EpochPar Ua Ub Uc e f ∧ EpochInv Ua Ub Uc e τ ∧ 24 + k ≤ Uc := by
    intro k
    induction k with
    | zero => exact ⟨12, 16, 24, 2, 3, 114, epoch_base.1, epoch_base.2, le_rfl⟩
    | succ k ih =>
      obtain ⟨Ua, Ub, Uc, e, f, τ, hP, hI, hk⟩ := ih
      obtain ⟨τ', hP', hI'⟩ := epoch_step hP hI
      have : Uc < 2 * Ub := by
        obtain ⟨h1, h2, h3, -, -⟩ := hP; have := Nat.one_le_two_pow (n := e); omega
      exact ⟨Ub, Uc, 2 * Ub, f, e + 1, τ', hP', hI', by omega⟩
  obtain ⟨Ua, Ub, Uc, e, f, τ, -, hI, hk⟩ := hall y
  obtain ⟨j, -, hj⟩ := hI.1 y hy (by omega)
  exact ⟨j, hj⟩

end FactorCounting.Tree
