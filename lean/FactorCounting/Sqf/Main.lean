import FactorCounting.Sqf.Bound
import FactorCounting.NT.SqfIneq

/-!
# Every positive integer occurs in the squarefree-enumeration world (notes/06 §6.4(a), notes/03 §4d)

If 3 occurred only finitely often, `sqf_theoremA` gives `cnt n v ≤ W(ω(e v))`, `W(k) = 2(3A)^k k!`. Let
`M = Mx N` and `μ = M^{1/(4q)}`, `q = c + 2`, `3A ≤ 2^c`. Then, for every `u ≤ M`:
* if `u ≤ μ^4`: `occ N u ≤ W(ω(e u)) ≤ 2 (8u)^{c+1} ≤ 2·8^{c+1} μ^{4q-2}`;
* if `u > μ^4`: the occurrences of `u` have distinct predecessors `v ≤ M` with `ω(e v) ≥ k`, `k` least with
  `W(k) ≥ u`; their number is `≤ e(M) L^k / k! ≤ 16 M (3AL)^k / u ≤ 16 μ^{4q-2}` (`count_omega_ge`, `NT.sqf_N1`).
Since `M = a j = Σ_{u : e u ∣ e v} occ(u)` over `≤ 2^{ω(e v)} ≤ μ` values (`NT.sqf_N2`), `μ^{4q} ≤ K μ^{4q-1}`, so
`M ≤ K^{4q}`: the maximum is bounded, contradicting `N ≤ (Mx N)^2`.

* `three_recurs`, **`sqf_all_appear`**, and `sqf_all_appear'` (definition-free form).
-/

namespace FactorCounting.Sqf

open Finset

lemma occ_le_cnt (n v : ℕ) : occ n v ≤ cnt n v := by
  rw [occ_def, cnt_def]
  apply card_le_card
  intro j hj
  simp only [mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2 ▸ refl_of sq _⟩

lemma occ_mono {n N : ℕ} (h : n ≤ N) (v : ℕ) : occ n v ≤ occ N v := by
  rw [occ_def, occ_def]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_range] at hj ⊢
  exact ⟨by omega, hj.2⟩

lemma cnt_le_sum_occ (n v : ℕ) (hv : 1 ≤ v) :
    cnt n v ≤ ∑ u ∈ (Icc 1 v).filter (fun u => sq u v), occ n u := by
  classical
  rw [cnt_def, card_eq_sum_card_fiberwise (f := a) (t := (Icc 1 v).filter (fun u => sq u v))]
  · apply le_of_eq
    apply sum_congr rfl
    intro u hu
    rw [occ_def]
    congr 1
    ext j
    simp only [mem_filter] at hu ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hu.2⟩, h2⟩
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    simp only [mem_coe, mem_filter, mem_Icc]
    have hpos := a_pos j
    exact ⟨⟨hpos, (e_le_e hpos hv).mp (Nat.le_of_dvd (e_pos v) hj.2)⟩, hj.2⟩

lemma card_rel_le (v : ℕ) (hv : 1 ≤ v) : ((Icc 1 v).filter (fun u => sq u v)).card ≤ 2 ^ om (e v) := by
  refine le_trans ?_ (card_divisors_sqf (e_sqf v))
  refine card_le_card_of_injOn e ?_ ?_
  · intro u hu
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hu
    simp only [mem_coe, Nat.mem_divisors]
    exact ⟨hu.2, (e_pos v).ne'⟩
  · intro x hx y hy h
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx hy
    exact e_inj hx.1.1 hy.1.1 h

lemma W_le {A c : ℕ} (hc : 3 * A ≤ 2 ^ c) {s : ℕ} (hs : Squarefree s) : W A (om s) ≤ 2 * s ^ (c + 1) := by
  unfold W
  have h1 : (3 * A) ^ om s ≤ s ^ c :=
    calc (3 * A) ^ om s ≤ (2 ^ c) ^ om s := Nat.pow_le_pow_left hc _
      _ = (2 ^ om s) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ s ^ c := Nat.pow_le_pow_left (two_pow_om_le hs) _
  have h2 := factorial_om_le hs
  calc 2 * (3 * A) ^ om s * (om s).factorial ≤ 2 * s ^ c * s := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 2 * s ^ (c + 1) := by ring

lemma log_le_natLog (m : ℕ) (hm : 1 ≤ m) : Real.log m ≤ Nat.log 2 m + 1 := by
  have h1 : (m : ℝ) < 2 ^ (Nat.log 2 m + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
  have h2 : Real.log m < (Nat.log 2 m + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by exact_mod_cast hm) (by exact_mod_cast h1)
  have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h4 : (0 : ℝ) ≤ (Nat.log 2 m + 1 : ℕ) := Nat.cast_nonneg _
  push_cast at h2 h4
  nlinarith

lemma log_bound {M : ℕ} (hM : 16 ≤ M) :
    ∑ p ∈ primesTo (e M), (1 : ℝ) / p ≤ 9 * ((Nat.log 2 (Nat.log 2 M) : ℝ) + 2) := by
  set m := 2 * (Nat.log 2 M + 1)
  have hl1 : 1 ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hX : e M ≤ 2 ^ m := by
    have h1 := e_le M (by omega)
    have h2 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    have h3 : 4 * M + 4 ≤ M * M := by nlinarith
    have h4 : M * M ≤ 2 ^ (Nat.log 2 M + 1) * 2 ^ (Nat.log 2 M + 1) := Nat.mul_le_mul h2.le h2.le
    rw [← pow_add] at h4
    have : Nat.log 2 M + 1 + (Nat.log 2 M + 1) = m := by omega
    rw [this] at h4
    omega
  have hrec := recip_primes_le hX
  have hH := harmonic_le_one_add_log m
  have hlog := log_le_natLog m (by omega)
  have hlm : Nat.log 2 m ≤ Nat.log 2 (Nat.log 2 M) + 2 := by
    have : m = (Nat.log 2 M + 1) * 2 := by omega
    rw [this, Nat.log_mul_base (by norm_num) (by omega)]
    have : Nat.log 2 (Nat.log 2 M + 1) ≤ Nat.log 2 (Nat.log 2 M * 2) := Nat.log_monotone (by omega)
    rw [Nat.log_mul_base (by norm_num) (by omega)] at this
    omega
  have hlm' : (Nat.log 2 m : ℝ) ≤ Nat.log 2 (Nat.log 2 M) + 2 := by exact_mod_cast hlm
  have h0 : (0 : ℝ) ≤ Nat.log 2 (Nat.log 2 M) := Nat.cast_nonneg _
  linarith

/-- The core estimate: under NoRec3 the maximum is bounded once it is large. -/
theorem Mx_le_of_large {A c M1 M2 N : ℕ} (hA : 1 ≤ A)
    (hW : ∀ v, 1 ≤ v → ∀ n, cnt n v ≤ W A (om (e v))) (hc : 3 * A ≤ 2 ^ c)
    (hN1 : ∀ M ≥ M1, ∀ k : ℕ, k.factorial ≤ M →
      (27 * A * (Nat.log 2 (Nat.log 2 M) + 2)) ^ (2 * (c + 2) * (k + 1)) ≤ M)
    (hN2 : ∀ M ≥ M2, ∀ k : ℕ, k.factorial ≤ 8 * M → 2 ^ (4 * (c + 2) * k) ≤ M)
    (hM : M1 + M2 + 2 ^ (4 * (c + 2)) + 16 ≤ Mx N) :
    Mx N ≤ (2 * 8 ^ (c + 1) + 17) ^ (4 * (c + 2)) := by
  classical
  set M := Mx N with hMdef
  set n := 4 * (c + 2) with hn
  have hn0 : n ≠ 0 := by omega
  have hMM1 : M1 ≤ M := le_trans (by omega : M1 ≤ M1 + M2) (le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hM))
  have hMM2 : M2 ≤ M := le_trans (by omega : M2 ≤ M1 + M2) (le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hM))
  have hM2n : 2 ^ n ≤ M := le_trans (by omega : 2 ^ n ≤ M1 + M2 + 2 ^ n) (le_trans (Nat.le_add_right _ _) hM)
  have hM16 : 16 ≤ M := le_trans (Nat.le_add_left _ _) hM
  have hMpos : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set μ : ℝ := (M : ℝ) ^ ((n : ℝ)⁻¹) with hμdef
  have hμ : μ ^ n = M := Real.rpow_inv_natCast_pow hMpos hn0
  have hμ0 : 0 ≤ μ := Real.rpow_nonneg hMpos _
  have root : ∀ y : ℝ, 0 ≤ y → y ^ n ≤ M → y ≤ μ := fun y _ h =>
    le_of_pow_le_pow_left₀ hn0 hμ0 (by rw [hμ]; exact h)
  have hμ2 : 2 ≤ μ := root 2 (by norm_num) (by exact_mod_cast hM2n)
  have hμ1 : 1 ≤ μ := by linarith
  have hμ' : μ ^ (4 * c + 8) = M := by rw [show 4 * c + 8 = n by omega]; exact hμ
  -- (i) 2^{ω(e v)} ≤ μ for v ≤ M
  have hi : ∀ v, 1 ≤ v → v ≤ M → (2 : ℝ) ^ om (e v) ≤ μ := by
    intro v hv hvM
    apply root _ (by positivity)
    have hk : (om (e v)).factorial ≤ 8 * M := by
      have := factorial_om_le (e_sqf v); have := e_le v hv; omega
    have := hN2 M hMM2 _ hk
    rw [← pow_mul, mul_comm (om (e v)) n]
    exact_mod_cast this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * 8 ^ (c + 1) + 17 := ⟨_, rfl⟩
  have hKr : (K : ℝ) = 2 * 8 ^ (c + 1) + 17 := by rw [hK]; push_cast; ring
  -- (ii) small values
  have hsmall : ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ μ ^ 4 → (occ N u : ℝ) ≤ 2 * 8 ^ (c + 1) * μ ^ (4 * c + 6) := by
    intro u hu hμu
    have h1 : occ N u ≤ 2 * (e u) ^ (c + 1) :=
      (occ_le_cnt N u).trans ((hW u hu N).trans (W_le hc (e_sqf u)))
    have h2 : e u ≤ 8 * u := by have := e_le u hu; omega
    have h3 : (occ N u : ℝ) ≤ 2 * (8 * (u : ℝ)) ^ (c + 1) := by
      have : occ N u ≤ 2 * (8 * u) ^ (c + 1) := h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
      exact_mod_cast this
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    calc (occ N u : ℝ) ≤ 2 * (8 * (u : ℝ)) ^ (c + 1) := h3
      _ = 2 * 8 ^ (c + 1) * (u : ℝ) ^ (c + 1) := by ring
      _ ≤ 2 * 8 ^ (c + 1) * (μ ^ 4) ^ (c + 1) := by gcongr
      _ = 2 * 8 ^ (c + 1) * μ ^ (4 * c + 4) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 * 8 ^ (c + 1) * μ ^ (4 * c + 6) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ1 (by omega)) (by positivity)
  -- (iii) large values
  have hlarge : ∀ u : ℕ, 1 ≤ u → u ≤ M → μ ^ 4 < (u : ℝ) → (occ N u : ℝ) ≤ 1 + 16 * μ ^ (4 * c + 6) := by
    intro u hu huM hμu
    have hpred := occ_le_pred hW N u
    have ex : ∃ k, u ≤ W A k := ⟨u, by
      unfold W
      have := Nat.self_le_factorial u
      have : 1 ≤ 2 * (3 * A) ^ u := by have := Nat.one_le_pow u (3 * A) (by omega); omega
      nlinarith⟩
    set k := Nat.find ex with hkdef
    have hk : u ≤ W A k := Nat.find_spec ex
    have hsub : (Icc 1 M).filter (fun v => u ≤ W A (om (e v))) ⊆ (Icc 1 M).filter (fun v => k ≤ om (e v)) := by
      intro v hv
      simp only [mem_filter] at hv ⊢
      exact ⟨hv.1, Nat.find_min' ex hv.2⟩
    have hM1 : 1 ≤ M := by omega
    have htrans := card_filter_e (fun s => k ≤ om s) hM1
    have hIcc : Icc 1 (e M) = Ioc 0 (e M) := by ext x; simp only [mem_Icc, mem_Ioc]; omega
    rw [hIcc] at htrans
    set Ccount := ((Ioc 0 (e M)).filter (fun s => Squarefree s ∧ k ≤ om s)).card with hCdef
    have hcount := count_omega_ge (e M) k
    -- k ≥ 1
    have hu16 : (16 : ℝ) < u := by
      have : (2 : ℝ) ^ 4 ≤ μ ^ 4 := by gcongr
      norm_num at this; linarith
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this] at hk
      unfold W at hk; simp at hk
      have : (u : ℝ) ≤ 2 := by exact_mod_cast hk
      linarith
    -- (k-1)! ≤ M
    have hkm : (k - 1).factorial ≤ M := by
      have hlt := Nat.find_min ex (show k - 1 < k by omega)
      push Not at hlt
      have : (k - 1).factorial ≤ W A (k - 1) := by
        unfold W
        have := Nat.one_le_pow (k - 1) (3 * A) (by omega)
        nlinarith
      omega
    have hN1' := hN1 M hMM1 (k - 1) hkm
    rw [show k - 1 + 1 = k by omega] at hN1'
    -- L bound
    have hL := log_bound (M := M) hM16
    set L := ∑ p ∈ primesTo (e M), (1 : ℝ) / p with hLdef
    have hL0 : 0 ≤ L := sum_nonneg fun p _ => by positivity
    set ll : ℝ := (Nat.log 2 (Nat.log 2 M) : ℝ) + 2 with hll
    have hll0 : 0 ≤ ll := by positivity
    have h3AL : 3 * (A : ℝ) * L ≤ 27 * A * ll := by
      have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
      nlinarith
    have hpow : (3 * (A : ℝ) * L) ^ k ≤ μ ^ 2 := by
      apply le_of_pow_le_pow_left₀ hn0 (by positivity)
      have h1 : ((3 * (A : ℝ) * L) ^ k) ^ n ≤ ((27 * A * ll) ^ k) ^ n := by gcongr
      have h2 : ((27 * (A : ℝ) * ll) ^ k) ^ n = (((27 * A * ll) ^ (2 * (c + 2) * k)) ^ 2) := by
        rw [← pow_mul, ← pow_mul]; congr 1; rw [hn]; ring
      have h3 : (27 * (A : ℝ) * ll) ^ (2 * (c + 2) * k) ≤ M := by
        have := hN1'
        rw [hll]; exact_mod_cast this
      have h4 : (μ ^ 2) ^ n = (M : ℝ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hμ]
      rw [h4]
      calc ((3 * (A : ℝ) * L) ^ k) ^ n ≤ ((27 * A * ll) ^ (2 * (c + 2) * k)) ^ 2 := h1.trans (le_of_eq h2)
        _ ≤ (M : ℝ) ^ 2 := by gcongr
    -- u ≤ 2 (3A)^k k!
    have hWk : (u : ℝ) ≤ 2 * (3 * A : ℝ) ^ k * k.factorial := by
      have := hk; unfold W at this; exact_mod_cast this
    have heM : (e M : ℝ) ≤ 8 * M := by have := e_le M hM1; exact_mod_cast (show e M ≤ 8 * M by omega)
    have hCu : (Ccount : ℝ) * u ≤ 16 * M * μ ^ 2 := by
      have hC0 : (0 : ℝ) ≤ Ccount := Nat.cast_nonneg _
      calc (Ccount : ℝ) * u ≤ Ccount * (2 * (3 * A : ℝ) ^ k * k.factorial) := by gcongr
        _ = 2 * (3 * A : ℝ) ^ k * (Ccount * k.factorial) := by ring
        _ ≤ 2 * (3 * A : ℝ) ^ k * ((e M : ℝ) * L ^ k) := by gcongr
        _ = 2 * (e M : ℝ) * (3 * A * L) ^ k := by rw [mul_pow]; ring
        _ ≤ 2 * (8 * M) * μ ^ 2 := by gcongr
        _ = 16 * M * μ ^ 2 := by ring
    have hC : (Ccount : ℝ) ≤ 16 * μ ^ (4 * c + 6) := by
      have hμ4 : 0 < μ ^ 4 := by positivity
      have hMμ : (M : ℝ) = μ ^ (4 * c + 6) * μ ^ 2 := by rw [← hμ', ← pow_add]
      have h1 : (Ccount : ℝ) * μ ^ 4 ≤ (Ccount : ℝ) * u :=
        mul_le_mul_of_nonneg_left hμu.le (Nat.cast_nonneg _)
      have h2 : (Ccount : ℝ) * μ ^ 4 ≤ 16 * μ ^ (4 * c + 6) * μ ^ 4 := by
        calc (Ccount : ℝ) * μ ^ 4 ≤ 16 * M * μ ^ 2 := h1.trans hCu
          _ = 16 * μ ^ (4 * c + 6) * μ ^ 4 := by rw [hMμ]; ring
      exact le_of_mul_le_mul_right h2 hμ4
    have hcard : (((Icc 1 M).filter (fun v => u ≤ W A (om (e v)))).card : ℝ) ≤ Ccount := by
      have := (card_le_card hsub).trans (le_of_eq htrans)
      exact_mod_cast this
    have : (occ N u : ℝ) ≤ 1 + (((Icc 1 M).filter (fun v => u ≤ W A (om (e v)))).card : ℝ) := by
      exact_mod_cast hpred
    linarith
  -- (iv) uniform bound
  have hocc : ∀ u : ℕ, 1 ≤ u → u ≤ M → (occ N u : ℝ) ≤ K * μ ^ (4 * c + 6) := by
    intro u hu huM
    have hμE : 1 ≤ μ ^ (4 * c + 6) := one_le_pow₀ hμ1
    rw [hKr]
    rcases le_or_gt (u : ℝ) (μ ^ 4) with h | h
    · have := hsmall u hu h
      have : (0 : ℝ) ≤ 17 * μ ^ (4 * c + 6) := by positivity
      nlinarith
    · have := hlarge u hu huM h
      have : (0 : ℝ) ≤ 2 * 8 ^ (c + 1) * μ ^ (4 * c + 6) := by positivity
      nlinarith
  -- (v) the maximum is a counter value
  obtain ⟨j, hjN, hj⟩ := exists_eq_Mx N
  have hj0 : j ≠ 0 := by
    intro h; rw [h, a_zero] at hj; omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set v := a i with hv
  have hv1 : 1 ≤ v := a_pos i
  have hvM : v ≤ M := le_Mx (by omega)
  have hMcnt : M = cnt i v := by rw [hMdef, ← hj, a_succ]
  have hsum := cnt_le_sum_occ i v hv1
  have hU := card_rel_le v hv1
  have hbound : (M : ℝ) ≤ μ * (K * μ ^ (4 * c + 6)) := by
    have h1 : (M : ℝ) ≤ ∑ u ∈ (Icc 1 v).filter (fun u => sq u v), (occ N u : ℝ) := by
      rw [hMcnt]
      have : cnt i v ≤ ∑ u ∈ (Icc 1 v).filter (fun u => sq u v), occ N u :=
        hsum.trans (sum_le_sum fun u _ => occ_mono (by omega) u)
      exact_mod_cast this
    have h2 : ∑ u ∈ (Icc 1 v).filter (fun u => sq u v), (occ N u : ℝ) ≤
        ∑ _u ∈ (Icc 1 v).filter (fun u => sq u v), (K * μ ^ (4 * c + 6) : ℝ) := by
      apply sum_le_sum
      intro u hu
      simp only [mem_filter, mem_Icc] at hu
      exact hocc u hu.1.1 (hu.1.2.trans hvM)
    rw [sum_const, nsmul_eq_mul] at h2
    have h3 : (((Icc 1 v).filter (fun u => sq u v)).card : ℝ) ≤ μ := by
      have : (((Icc 1 v).filter (fun u => sq u v)).card : ℝ) ≤ (2 : ℝ) ^ om (e v) := by exact_mod_cast hU
      exact this.trans (hi v hv1 hvM)
    have hKμ : (0 : ℝ) ≤ K * μ ^ (4 * c + 6) := by positivity
    calc (M : ℝ) ≤ _ := h1.trans h2
      _ ≤ μ * (K * μ ^ (4 * c + 6)) := by gcongr
  have hμK : μ ≤ K := by
    have hMμ : (M : ℝ) = μ * μ ^ (4 * c + 7) := by rw [← hμ']; ring
    have hpos : 0 < μ ^ (4 * c + 7) := by positivity
    have : μ * μ ^ (4 * c + 7) ≤ K * μ ^ (4 * c + 7) := by
      calc μ * μ ^ (4 * c + 7) = (M : ℝ) := hMμ.symm
        _ ≤ μ * (K * μ ^ (4 * c + 6)) := hbound
        _ = K * μ ^ (4 * c + 7) := by ring
    exact le_of_mul_le_mul_right this hpos
  have : (M : ℝ) ≤ (K : ℝ) ^ n := by
    rw [← hμ]; gcongr
  rw [← hK]
  exact_mod_cast this

/-- The maximum is bounded if 3 occurs only finitely often. -/
theorem Mx_bounded (h3 : ∃ T, ∀ n > T, a n ≠ 3) : ∃ Z, ∀ N, Mx N ≤ Z := by
  obtain ⟨A, hA, hW⟩ := sqf_theoremA h3
  set c := 3 * A
  have hc : 3 * A ≤ 2 ^ c := Nat.lt_two_pow_self.le
  obtain ⟨M1, hM1⟩ := NT.sqf_N1 (27 * A) (c + 2)
  obtain ⟨M2, hM2⟩ := NT.sqf_N2 (c + 2) 8
  refine ⟨M1 + M2 + 2 ^ (4 * (c + 2)) + 16 + (2 * 8 ^ (c + 1) + 17) ^ (4 * (c + 2)), fun N => ?_⟩
  by_cases hbig : M1 + M2 + 2 ^ (4 * (c + 2)) + 16 ≤ Mx N
  · exact (Mx_le_of_large hA hW hc hM1 hM2 hbig).trans (Nat.le_add_left _ _)
  · exact (le_of_lt (not_le.mp hbig)).trans (Nat.le_add_right _ _)

/-- **3 occurs infinitely often.** -/
theorem three_recurs : ∀ N, ∃ n > N, a n = 3 := by
  by_contra h
  push Not at h
  obtain ⟨T, hT⟩ := h
  obtain ⟨Z, hZ⟩ := Mx_bounded ⟨T, fun n hn => hT n hn⟩
  have h1 := le_Mx_sq (Z ^ 2 + 1)
  have h2 := Nat.pow_le_pow_left (hZ (Z ^ 2 + 1)) 2
  omega

/-- **Every positive integer occurs in the squarefree-enumeration world.** -/
theorem sqf_all_appear : ∀ k, 1 ≤ k → ∃ n, a n = k :=
  all_appear_of_three_recurs three_recurs

/-- Any sequence satisfying the recurrence is `a`. -/
theorem eq_a {f : ℕ → ℕ} (h0 : f 0 = 1)
    (hs : ∀ n, f (n + 1) = ((range (n + 1)).filter (fun j => e (f j) ∣ e (f n))).card) :
    ∀ n, f n = a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [h0, a_zero]
  · rw [hs, a_succ, cnt_def]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, h⟩; refine ⟨hj, ?_⟩; unfold sq; rwa [← ih j (by omega), ← ih n (by omega)]
    · rintro ⟨hj, h⟩; refine ⟨hj, ?_⟩; unfold sq at h; rwa [ih j (by omega), ih n (by omega)]

/-- **Squarefree world, definition-free form.** With `e m = Nat.nth Squarefree (m - 1)` (the `m`-th squarefree
number, 1-based), every sequence with `f 0 = 1`, `f (n+1) = #{j ≤ n : e (f j) ∣ e (f n)}` takes every positive
integer value. -/
theorem sqf_all_appear' {f : ℕ → ℕ} (h0 : f 0 = 1)
    (hs : ∀ n, f (n + 1) = ((range (n + 1)).filter
      (fun j => Nat.nth Squarefree (f j - 1) ∣ Nat.nth Squarefree (f n - 1))).card) :
    ∀ k, 1 ≤ k → ∃ n, f n = k := by
  intro k hk
  obtain ⟨n, hn⟩ := sqf_all_appear k hk
  exact ⟨n, by rw [eq_a h0 hs n, hn]⟩

end FactorCounting.Sqf
