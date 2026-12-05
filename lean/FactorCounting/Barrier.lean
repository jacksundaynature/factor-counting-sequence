import FactorCounting.NotH2

/-!
# Crossing a non-value; the early barrier

* `D_mono_dvd`: `x ∣ y → D n x ≤ D n y`.
* `crossing` (unconditional): if `g` is not a value and the counter `D · x` steps from below `g`
  to `g` at time `s+1`, then `F (s+1)` is a proper divisor of `x` and `F (s+2) < g`.
* `early_barrier` (unconditional): if `g` is not a value and all successors after time `T` are
  `≥ g`, then every term after `T` is divisible by at least `g` of the terms `F 0, …, F T`.
* `early_barrier_notH2`: under NOT-H2 such a `T` exists for every non-value `g`.
-/

namespace FactorCounting

lemma D_mono_dvd (n : ℕ) {x y : ℕ} (hxy : x ∣ y) : D n x ≤ D n y := by
  unfold D
  refine Finset.card_le_card (fun j hj => ?_)
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.trans hxy⟩

theorem crossing {g x s : ℕ} (hg : ∀ n, F n ≠ g) (hlt : D s x < g) (heq : D (s + 1) x = g) :
    F (s + 1) ∣ x ∧ F (s + 1) ≠ x ∧ F (s + 2) < g := by
  have hstep := D_succ s x
  have hdvd : F (s + 1) ∣ x := by
    by_contra hnd
    rw [if_neg hnd] at hstep
    omega
  have hle : F (s + 2) ≤ g := by
    rw [F_succ, ← heq]; exact D_mono_dvd _ hdvd
  have hne : F (s + 2) ≠ g := hg _
  refine ⟨hdvd, fun hx => ?_, by omega⟩
  apply hne
  rw [F_succ, hx, heq]

theorem early_barrier {g T : ℕ} (hg : ∀ n, F n ≠ g) (hT : ∀ s > T, g ≤ F (s + 1)) :
    ∀ t > T, g ≤ D T (F t) := by
  intro t ht
  by_contra hcon
  push Not at hcon
  set x := F t
  have hfin : g ≤ D (T + (t - T)) x := by
    rw [show T + (t - T) = t by omega, ← F_succ]; exact hT t ht
  classical
  have ex : ∃ k, g ≤ D (T + k) x := ⟨t - T, hfin⟩
  set k := Nat.find ex with hk
  have hkspec : g ≤ D (T + k) x := Nat.find_spec ex
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0, Nat.add_zero] at hkspec; omega
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hprev : D (T + k') x < g := by
    have := Nat.find_min ex (show k' < k by omega)
    omega
  have hstep := D_succ (T + k') x
  have heq : D (T + k' + 1) x = g := by
    rw [show T + k' + 1 = T + k by omega] at hstep ⊢
    split_ifs at hstep <;> omega
  have hc : F (T + k' + 1 + 1) < g := (crossing hg hprev heq).2.2
  have := hT (T + k' + 1) (by omega)
  omega

/-- Under NOT-H2, for every non-value `g` there is a time `T` after which every term is divisible
by at least `g` of the terms `F 0, …, F T` (counted with multiplicity). -/
theorem early_barrier_notH2 (h : NotH2) {g : ℕ} (hg : ∀ n, F n ≠ g) :
    ∃ T, ∀ t > T, g ≤ D T (F t) := by
  obtain ⟨T, hT⟩ := eventually_gt h g
  exact ⟨T, early_barrier hg fun s hs => (hT (s + 1) (by omega)).le⟩

/-- **General barrier (unconditional).** If every successor after time `T` is `≥ g`, then every
`x` having a divisor among the terms after `T` already satisfies `D T x + 1 ≥ g`. -/
theorem barrier_general {g T x s : ℕ} (hT : ∀ s > T, g ≤ F (s + 1)) (hs : T < s) (hdiv : F s ∣ x) :
    g ≤ D T x + 1 := by
  by_contra hcon
  push Not at hcon
  classical
  have hreach : D T x + 1 ≤ D (T + (s - T)) x := by
    rw [show T + (s - T) = s by omega]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h1 := D_succ s' x
    rw [if_pos hdiv] at h1
    have h2 := D_mono x (show T ≤ s' by omega)
    omega
  have ex : ∃ k, D T x + 1 ≤ D (T + k) x := ⟨s - T, hreach⟩
  set k := Nat.find ex
  have hk : D T x + 1 ≤ D (T + k) x := Nat.find_spec ex
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hk; simp at hk
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hprev : D (T + k') x < D T x + 1 := by
    have := Nat.find_min ex (show k' < k by omega); omega
  have hstep := D_succ (T + k') x
  rw [show T + k' + 1 = T + k by omega] at hstep
  have hdv : F (T + k) ∣ x := by
    by_contra hnd; rw [if_neg hnd] at hstep; omega
  have hval : D (T + k) x = D T x + 1 := by
    have := D_mono x (show T ≤ T + k' by omega)
    split_ifs at hstep <;> omega
  have hsucc : F (T + k + 1) ≤ D (T + k) x := by
    rw [F_succ]; exact D_mono_dvd _ hdv
  have := hT (T + k) (by omega)
  omega

end FactorCounting
