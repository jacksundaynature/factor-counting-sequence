import FactorCounting.MainOfF

/-!
# The counterexample-structure chain inside a window (notes/04 §31.1, paper §12.1 / Remark 11.1)

`Runs`, `Multiplicity`, `TheoremA`, `MainOfF` (the theory notes) prove the run bound, the multiplicity
recursion, `occ ≤ (2Jτ)^Ω`, the successor bound and the small-value count under the GLOBAL hypothesis
NOT-H2. Their proofs use NOT-H2 only through "no term `x ≥ 2` has `x % P = 1`", and only at the times
inside the run being bounded. Here the same chain is redone, as adapted copies (the original files are
not modified), under the LOCAL hypothesis

  `NoOneMod c N P`: no term at a time in `(c, N]` is `≥ 2` and `≡ 1 (mod P)`,

which `Localised.localised_divisor` supplies (with `P = (c+1)!`) when no `3` occurs in `(c, N+1]`.
Occurrences before the window enter only through `occ c v ≤ c + 1`.

* `run_values_loc`: `run_values` with the location `n ∈ [a+1, b+1]` of the produced time.
* `run_bound_win`, `occ_run_win`: the run bound for runs inside `(c, N-1]`.
* `occ_window_le_win`, `occ_le_mul_win`: `occ M v ≤ occ c v + J (1 + E M v)`, `J = P - 1`.
* `occ_le_pow_win`: `occ M v ≤ (2 J' τ(v))^{Ω v}` for all `M < N`, `J' = P + c`.
* `succ_le_win`, `count_small_win`, `count_lowOmega_win`: the successor bound and the closing count:
  `#{n ∈ (0, M] : Ω(F n) < k} ≤ Bd J' k` whenever `NoOneMod c (M+2) P`.
-/

namespace FactorCounting

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- No term at a time in `(c, N]` is `≥ 2` and `≡ 1 (mod P)`. -/
def NoOneMod (c N P : ℕ) : Prop := ∀ n, c < n → n ≤ N → 2 ≤ F n → F n % P ≠ 1

/-- `run_values` with the location of the produced time. -/
theorem run_values_loc {a v : ℕ} (ha : F a = v) :
    ∀ b, a ≤ b → F b = v → (∀ j, a < j → j ≤ b → F j ∣ v → F j = v) →
    ∀ c, F (a + 1) ≤ c → c ≤ F (b + 1) → ∃ n, a + 1 ≤ n ∧ n ≤ b + 1 ∧ F n = c := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hab hb hfree c hc1 hc2
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨a + 1, le_rfl, le_rfl, by omega⟩
  · classical
    let s := (Finset.Ico a b).filter (fun j => F j = v)
    have hs : s.Nonempty := ⟨a, by simp [s, ha, hlt]⟩
    have hb'mem : s.max' hs ∈ s := s.max'_mem hs
    set b' := s.max' hs with hb'def
    simp only [s, Finset.mem_filter, Finset.mem_Ico] at hb'mem
    have hmax : ∀ j, a ≤ j → j < b → F j = v → j ≤ b' := fun j h1 h2 h3 =>
      s.le_max' j (by simp [s, h1, h2, h3])
    have hfr := freeze (a := b') (b := b) hb'mem.1.2.le hb'mem.2 hb
      (fun j h1 h2 h3 => hfree j (by omega) h2 h3)
    have hocc : occ b v = occ b' v + 1 := by
      rw [occ_split v hb'mem.1.2.le]
      congr 1
      rw [Finset.card_eq_one]
      refine ⟨b, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_contra hne
        have := hmax j (by omega) (by omega) h3
        omega
      · rintro rfl
        exact ⟨⟨by omega, by omega⟩, hb⟩
    have hstep : F (b + 1) = F (b' + 1) + 1 := by omega
    by_cases hc : c = F (b + 1)
    · exact ⟨b + 1, by omega, le_rfl, hc.symm⟩
    · obtain ⟨n, h1, h2, h3⟩ := ih b' hb'mem.1.2 hb'mem.1.1 hb'mem.2
        (fun j h1 h2 h3 => hfree j h1 (by omega) h3) c hc1 (by omega)
      exact ⟨n, h1, by omega, h3⟩

/-- **Run bound in the window.** -/
theorem run_bound_win {c N P : ℕ} (hP2 : 2 ≤ P) (hNo : NoOneMod c N P) :
    ∀ a b v, c < a → a ≤ b → b + 1 ≤ N → F a = v → F b = v →
      (∀ j, a < j → j ≤ b → F j ∣ v → F j = v) → F (b + 1) + 1 < F (a + 1) + P := by
  intro a b v hca hab hbN ha hb hfree
  by_contra hcon
  push Not at hcon
  set s := F (a + 1) with hs
  have hs2 : 2 ≤ s := two_le_F (by omega)
  obtain ⟨q, r, hr, hqr⟩ : ∃ q r, r < P ∧ P * q + r = s - 1 + (P - 1) :=
    ⟨(s - 1 + (P - 1)) / P, (s - 1 + (P - 1)) % P, Nat.mod_lt _ (by omega), Nat.div_add_mod _ _⟩
  set y := P * q with hy
  have hx1 : (y + 1) % P = 1 := by
    rw [hy, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨n, hn1, hn2, hn⟩ := run_values_loc ha b hab hb hfree (y + 1) (by omega) (by omega)
  exact hNo n (by omega) (by omega) (by omega) (hn ▸ hx1)

theorem occ_run_win {c N P : ℕ} (hP2 : 2 ≤ P) (hNo : NoOneMod c N P) :
    ∀ a b v, c < a → a ≤ b → b + 1 ≤ N → F a = v → F b = v →
      (∀ j, a < j → j ≤ b → F j ∣ v → F j = v) → occ b v + 1 < occ a v + P := by
  intro a b v hca hab hbN ha hb hfree
  have h1 := run_bound_win hP2 hNo a b v hca hab hbN ha hb hfree
  have h2 := freeze hab ha hb hfree
  omega

/-- `occ_window_le` with the run bound needed only for runs inside `(c0, M]`. -/
lemma occ_window_le_win {P c0 M v : ℕ}
    (hP : ∀ a b, c0 < a → a ≤ b → b ≤ M → F a = v → F b = v →
      (∀ j, a < j → j ≤ b → F j ∣ v → F j = v) → occ b v + 1 < occ a v + P)
    (hcM : c0 ≤ M)
    (hfree : ∀ j, c0 < j → j ≤ M → F j ∣ v → F j ≠ v → F j = 1) :
    occ M v ≤ occ c0 v + (P - 1) := by
  classical
  set W := (Finset.Ico (c0 + 1) (M + 1)).filter (fun j => F j = v) with hW
  rw [occ_split v hcM]
  rcases W.eq_empty_or_nonempty with hW0 | hWne
  · rw [← hW, hW0]; simp
  · set a := W.min' hWne
    set b := W.max' hWne
    have ha : a ∈ W := W.min'_mem hWne
    have hb : b ∈ W := W.max'_mem hWne
    simp only [hW, Finset.mem_filter, Finset.mem_Ico] at ha hb
    have hab : a ≤ b := W.min'_le_max' hWne
    have hWcount : W.card + occ c0 v = occ b v := by
      rw [occ_split v (show c0 ≤ b by omega)]
      have : (Finset.Ico (c0 + 1) (b + 1)).filter (fun j => F j = v) = W := by
        ext j
        simp only [hW, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have : j ≤ b := W.le_max' j (by
            simp only [hW, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, h3⟩)
          exact ⟨⟨h1, by omega⟩, h3⟩
      rw [this]; ring
    have hocca : occ a v = occ c0 v + 1 := by
      rw [occ_split v (show c0 ≤ a by omega)]
      congr 1
      rw [Finset.card_eq_one]
      refine ⟨a, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have : a ≤ j := W.min'_le j (by
          simp only [hW, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, by omega⟩, h3⟩)
        omega
      · rintro rfl; exact ⟨⟨ha.1.1, by omega⟩, ha.2⟩
    have hrun := hP a b (by omega) hab (by omega) ha.2 hb.2 (fun j hj1 hj2 hdv => by
      by_contra hne
      have h1 := hfree j (by omega) (by omega) hdv hne
      have hpos := F_pos j
      have hFa := F_pos a
      -- F j = 1 forces j ≤ 1 < a
      have : j ≤ 1 := by
        by_contra hj
        exact F_ne_one (n := j) (by omega) h1
      omega)
    have : W.card ≤ P - 1 := by omega
    rw [← hW] at *
    omega

/-- **Multiplicity recursion in the window.** -/
theorem occ_le_mul_win {c N P : ℕ} (hP2 : 2 ≤ P) (hNo : NoOneMod c N P) {v : ℕ} (hv : 2 ≤ v) :
    ∀ M, c ≤ M → M + 1 ≤ N → occ M v ≤ occ c v + (P - 1) * (1 + E M v) := by
  have hrun := occ_run_win hP2 hNo
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro hcM hMN
  classical
  set Z := (Finset.Ioc c M).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1) with hZ
  rcases Z.eq_empty_or_nonempty with hZ0 | hZne
  · have := occ_window_le_win (P := P) (c0 := c) (M := M) (v := v)
      (fun a b h1 h2 h3 h4 h5 h6 => hrun a b v h1 h2 (by omega) h4 h5 h6) hcM
      (fun j hj1 hj2 hdv hne => by
        by_contra h1
        have : j ∈ Z := by simp [hZ]; exact ⟨⟨hj1, hj2⟩, hdv, hne, h1⟩
        rw [hZ0] at this; simp at this)
    have : P - 1 ≤ (P - 1) * (1 + E M v) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · set j0 := Z.max' hZne
    have hj0 : j0 ∈ Z := Z.max'_mem hZne
    simp only [hZ, Finset.mem_filter, Finset.mem_Ioc] at hj0
    obtain ⟨i, hi⟩ : ∃ i, j0 = i + 1 := ⟨j0 - 1, by omega⟩
    have ih' := ih i (by omega) (by omega) (by omega)
    have hwin := occ_window_le_win (P := P) (c0 := j0) (M := M) (v := v)
      (fun a b h1 h2 h3 h4 h5 h6 => hrun a b v (by omega) h2 (by omega) h4 h5 h6) hj0.1.2
      (fun j hj1 hj2 hdv hne => by
        by_contra h1
        have : j ≤ j0 := Z.le_max' j (by simp [hZ]; exact ⟨⟨by omega, hj2⟩, hdv, hne, h1⟩)
        omega)
    have hoccj0 : occ j0 v = occ i v := by
      rw [hi, occ_succ, if_neg (by rw [← hi]; exact hj0.2.2.1)]; simp
    have hEN : E i v + 1 ≤ E M v := by
      unfold E
      have hsplit : (Finset.range (M + 1)).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1) ⊇
          insert j0 ((Finset.range (i + 1)).filter (fun j => F j ∣ v ∧ F j ≠ v ∧ F j ≠ 1)) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with rfl | hj
        · exact ⟨by omega, hj0.2⟩
        · exact ⟨by omega, hj.2⟩
      have := Finset.card_le_card hsplit
      rw [Finset.card_insert_of_notMem (by simp; omega)] at this
      exact this
    have : (P - 1) * (1 + E i v) + (P - 1) ≤ (P - 1) * (1 + E M v) := by
      have : (P - 1) * (1 + E i v) + (P - 1) = (P - 1) * (1 + (E i v + 1)) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    omega

lemma occ_le_succ (M v : ℕ) : occ M v ≤ M + 1 := by
  unfold occ
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **Theorem A in the window**: `occ M v ≤ (2 J' τ(v))^{Ω v}` for `M < N`, with `J' = P + c`. -/
theorem occ_le_pow_win {c N P : ℕ} (hP2 : 2 ≤ P) (hNo : NoOneMod c N P) :
    ∀ v, 2 ≤ v → ∀ M, M + 1 ≤ N → occ M v ≤ (2 * (P + c) * v.divisors.card) ^ (Ω v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv M hMN
  set J := P + c
  set t := v.divisors.card
  set k := Ω v
  have ht : 1 ≤ t := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hk : 1 ≤ k := cardFactors_pos_iff_one_lt.mpr (by omega)
  have hJ : 2 ≤ J := by omega
  have hbase : 1 ≤ 2 * J * t := by nlinarith
  have hpowk : 2 * J * t ≤ (2 * J * t) ^ k := by
    calc 2 * J * t = (2 * J * t) ^ 1 := (pow_one _).symm
      _ ≤ (2 * J * t) ^ k := Nat.pow_le_pow_right hbase hk
  by_cases hcM : M < c
  · have := occ_le_succ M v
    have h1 : 2 * J * 1 ≤ 2 * J * t := Nat.mul_le_mul_left _ ht
    have h2 : J = P + c := rfl
    have : c + 1 ≤ 2 * J * t := by omega
    omega
  push Not at hcM
  have hterm : ∀ d ∈ v.divisors.filter (fun d => 1 < d ∧ d < v), occ M d ≤ (2 * J * t) ^ (k - 1) := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdv, _⟩, h1, h2⟩ := hd
    have hrec := ih d h2 (by omega) M hMN
    have hΩ : Ω d ≤ k - 1 := by
      have := cardFactors_lt_of_dvd (by omega) hdv (by omega); omega
    have hτ : d.divisors.card ≤ t := card_divisors_mono (by omega) hdv
    calc occ M d ≤ (2 * J * d.divisors.card) ^ (Ω d) := hrec
      _ ≤ (2 * J * t) ^ (Ω d) := Nat.pow_le_pow_left (by gcongr) _
      _ ≤ (2 * J * t) ^ (k - 1) := Nat.pow_le_pow_right (by positivity) hΩ
  have hsum : E M v ≤ t * (2 * J * t) ^ (k - 1) := by
    refine (E_le_sum M v (by omega)).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  have hmain := occ_le_mul_win hP2 hNo hv M hcM hMN
  have hc := occ_le_succ c v
  set B := (2 * J * t) ^ (k - 1)
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by positivity)
  have hpow : (2 * J * t) ^ k = 2 * J * t * B := by
    simp only [B]; rw [← pow_succ']; congr 1; omega
  have h1 : (P - 1) * (1 + E M v) ≤ (P - 1) * (1 + t * B) := Nat.mul_le_mul_left _ (by omega)
  -- (c+1) + (P-1)(1 + tB) ≤ 2 (P + c) t B
  have h2 : c + 1 + (P - 1) * (1 + t * B) ≤ 2 * J * t * B := by
    have htB : 1 ≤ t * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (P - 1) * (1 + t * B) = (P - 1) + (P - 1) * (t * B) := by ring
    have e2 : 2 * J * t * B = 2 * ((P + c) * (t * B)) := by simp only [J]; ring
    have h3 : (P - 1) * (t * B) ≤ (P + c) * (t * B) := Nat.mul_le_mul_right _ (by omega)
    have h4 : c + 1 + (P - 1) ≤ (P + c) * (t * B) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ htB)
    omega
  omega

/-- **Successor bound in the window** (Theorem A form). -/
theorem succ_le_win {c N P : ℕ} (hP2 : 2 ≤ P) (hNo : NoOneMod c N P) {n : ℕ} (hn : 1 ≤ n)
    (hnN : n + 1 ≤ N) :
    F (n + 1) ≤ 2 + (F n).divisors.card * (2 * (P + c) * (F n).divisors.card) ^ (Ω (F n)) := by
  have hocc := occ_le_pow_win hP2 hNo
  set J := P + c
  rw [F_succ_two_add hn]
  set x := F n
  have hx : x ≠ 0 := (F_pos n).ne'
  have hterm : ∀ d ∈ x.divisors.erase 1, occ n d ≤ (2 * J * x.divisors.card) ^ (Ω x) := by
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨h1, hdx, _⟩ := hd
    have hd2 : 2 ≤ d := by
      have := Nat.pos_of_dvd_of_pos hdx (Nat.pos_of_ne_zero hx); omega
    calc occ n d ≤ (2 * J * d.divisors.card) ^ (Ω d) := hocc d hd2 n hnN
      _ ≤ (2 * J * x.divisors.card) ^ (Ω d) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (card_divisors_mono hx hdx)) _
      _ ≤ (2 * J * x.divisors.card) ^ (Ω x) := by
          apply Nat.pow_le_pow_right
          · have : 1 ≤ x.divisors.card :=
              Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx⟩
            positivity
          · rcases eq_or_ne d x with rfl | hne
            · exact le_rfl
            · exact (cardFactors_lt_of_dvd hx hdx hne).le
  have := Finset.sum_le_sum hterm
  rw [Finset.sum_const, smul_eq_mul] at this
  have hc : (x.divisors.erase 1).card ≤ x.divisors.card := Finset.card_erase_le
  have := Nat.mul_le_mul_right ((2 * J * x.divisors.card) ^ (Ω x)) hc
  omega

/-- **Small-value count in the window**: at most `2 + V (2J'V)^{log₂ V}` times `m ≤ M` have
`F m ≤ V`, if `M < N`. -/
theorem count_small_win {c N P : ℕ} (hP2 : 2 ≤ P) (hNo : NoOneMod c N P) {M : ℕ} (hMN : M + 1 ≤ N)
    (V : ℕ) :
    ((Finset.range (M + 1)).filter (fun m => F m ≤ V)).card ≤
      2 + V * (2 * (P + c) * V) ^ (Nat.log 2 V) := by
  classical
  have hocc := occ_le_pow_win hP2 hNo
  set J := P + c
  have hJ : 1 ≤ J := by omega
  rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := Finset.range (V + 1))]
  · have hfib : ∀ v ∈ Finset.range (V + 1),
        (((Finset.range (M + 1)).filter (fun m => F m ≤ V)).filter (fun m => F m = v)).card
          ≤ occ M v := by
      intro v _
      unfold occ
      apply Finset.card_le_card
      intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1.1, hm.2⟩
    refine (Finset.sum_le_sum hfib).trans ?_
    have h01 : ∀ v ∈ Finset.range (V + 1), occ M v ≤
        (if v < 2 then (if v = 1 then 2 else 0) else (2 * J * V) ^ (Nat.log 2 V)) := by
      intro v hv
      rw [Finset.mem_range] at hv
      split_ifs with h2 h1
      · subst h1
        unfold occ
        calc ((Finset.range (M + 1)).filter (fun j => F j = 1)).card
            ≤ ({0, 1} : Finset ℕ).card := by
              apply Finset.card_le_card; intro j hj
              simp only [Finset.mem_filter, Finset.mem_range] at hj
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_contra hc; exact F_ne_one (n := j) (by omega) hj.2
          _ ≤ 2 := Finset.card_le_two
      · have hv0 : v = 0 := by omega
        subst hv0
        unfold occ
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ h; have := F_pos j; omega
      · have hv2 : 2 ≤ v := by omega
        refine (hocc v hv2 M hMN).trans ?_
        have hτ : v.divisors.card ≤ V := (Nat.card_divisors_le_self v).trans (by omega)
        have hΩ : Ω v ≤ Nat.log 2 V :=
          (cardFactors_le_log (by omega)).trans (Nat.log_mono_right (by omega))
        have hbase : 1 ≤ 2 * J * V := by
          have : 1 ≤ V := by omega
          nlinarith
        calc (2 * J * v.divisors.card) ^ (Ω v) ≤ (2 * J * V) ^ (Ω v) :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hτ) _
          _ ≤ (2 * J * V) ^ (Nat.log 2 V) := Nat.pow_le_pow_right hbase hΩ
    refine (Finset.sum_le_sum h01).trans ?_
    rw [Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul]
    have hc1 : ((Finset.range (V + 1)).filter (fun v => v < 2) |>.filter (fun v => v = 1)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb; omega
    have hc2 : ((Finset.range (V + 1)).filter (fun v => ¬ v < 2)).card ≤ V := by
      calc ((Finset.range (V + 1)).filter (fun v => ¬ v < 2)).card
          ≤ (Finset.Ico 2 (V + 1)).card := by
            apply Finset.card_le_card; intro v hv
            simp only [Finset.mem_filter, Finset.mem_range] at hv
            simp only [Finset.mem_Ico]; omega
        _ ≤ V := by simp
    have := Nat.mul_le_mul_right ((2 * J * V) ^ (Nat.log 2 V)) hc2
    have := Nat.mul_le_mul_right 2 hc1
    omega
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hm
    simp only [Finset.mem_coe, Finset.mem_range]
    omega

/-- **Closing count in the window.** If no term at a time in `(c, M+2]` is `≥ 2` and `≡ 1 mod P`,
then for every `k`, `#{n ∈ (0, M] : Ω(F n) < k} ≤ Bd (P + c) k`. -/
theorem count_lowOmega_win {c M P : ℕ} (hP2 : 2 ≤ P) (hNo : NoOneMod c (M + 2) P) (k : ℕ) :
    ((Finset.Ioc 0 M).filter (fun n => Ω (F n) < k)).card ≤ Bd (P + c) k := by
  have hJ : 1 ≤ P + c := by omega
  set V := Vb (P + c) k
  set S := (Finset.Ioc 0 M).filter (fun n => Ω (F n) < k)
  have hmaps : ∀ n ∈ S, n + 1 ∈ (Finset.range (M + 1 + 1)).filter (fun m => F m ≤ V) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have h1 := succ_le_win hP2 hNo (n := n) (by omega) (by omega)
    have hτ := card_divisors_le_two_pow_cardFactors (F_pos n).ne'
    have hτk : (F n).divisors.card ≤ 2 ^ k := hτ.trans (Nat.pow_le_pow_right (by norm_num) hn.2.le)
    have hb1 : 1 ≤ 2 * (P + c) * 2 ^ k := by have := Nat.one_le_two_pow (n := k); nlinarith
    have hpow : (2 * (P + c) * (F n).divisors.card) ^ (Ω (F n)) ≤ (2 * (P + c) * 2 ^ k) ^ k :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hτk) _).trans (Nat.pow_le_pow_right hb1 hn.2.le)
    unfold V Vb
    exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul hτk hpow) 2)
  have hcard := Finset.card_le_card_of_injOn (fun n => n + 1) hmaps
    (fun a _ b _ hab => by simpa using hab)
  have hsmall := count_small_win hP2 hNo (M := M + 1) (by omega) V
  show S.card ≤ 2 + V * (2 * (P + c) * V) ^ (Nat.log 2 V)
  omega

end FactorCounting
