import FactorCounting.Gen

/-!
# Counter-visit identity and density bound for an arbitrary class map

`Eg g n s` = #{j ≤ n : g (c g j) ∣ s, g (c g j) ≠ s} (events of strictly smaller classes).
* `Dg_eq_cocc_add_Eg`: `Dg g n s = cocc g n s + Eg g n s`.
* `gen_counter_hit_exists`, `gen_counter_hit_unique`: unit-step counters hit every intermediate value
  exactly once, at a divisor event.
* `gen_nonvalue_count_le`: for `Y ≥ 1`, #{non-values in `(Y, Dg g n s]`} ≤ `Eg g n s`.
* `gen_density_bound`: if every integer `y > Y` coprime to `R` is a non-value, then
  `φ(R) (cocc g n s + Eg g n s) ≤ R · Eg g n s + R · φ(R) + φ(R) · Y` (for `Y ≥ 1`).
-/

namespace FactorCounting.Gen

variable {g : ℕ → ℕ}

/-- Events of strictly smaller classes dividing `s`. -/
def Eg (g : ℕ → ℕ) (n s : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun j => g (c g j) ∣ s ∧ g (c g j) ≠ s)).card

lemma Dg_eq_cocc_add_Eg (n s : ℕ) : Dg g n s = cocc g n s + Eg g n s := by
  unfold Dg cocc Eg
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : g (c g j) = s
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, h2 ▸ dvd_rfl⟩
      · exact ⟨h1, h2⟩
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2.2 h1

lemma Dg_zero_le (s : ℕ) : Dg g 0 s ≤ 1 := by
  have := Dg_le (g := g) 0 s; omega

theorem gen_counter_hit_exists {s a N y : ℕ} (haN : a ≤ N) (hy1 : Dg g a s < y)
    (hy2 : y ≤ Dg g N s) : ∃ t, a < t ∧ t ≤ N ∧ g (c g t) ∣ s ∧ Dg g t s = y := by
  classical
  have ex : ∃ k, y ≤ Dg g (a + k) s := ⟨N - a, by rw [show a + (N - a) = N by omega]; exact hy2⟩
  set k := Nat.find ex
  have hk : y ≤ Dg g (a + k) s := Nat.find_spec ex
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hk; simp at hk; omega
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hprev : Dg g (a + k') s < y := by
    have := Nat.find_min ex (show k' < k by omega); omega
  have hkN : k ≤ N - a := Nat.find_min' ex (by rw [show a + (N - a) = N by omega]; exact hy2)
  have hstep := Dg_succ (g := g) (a + k') s
  rw [show a + k' + 1 = a + k by omega] at hstep
  have hdv : g (c g (a + k)) ∣ s := by
    by_contra hnd; rw [if_neg hnd] at hstep; omega
  rw [if_pos hdv] at hstep
  exact ⟨a + k, by omega, by omega, hdv, by omega⟩

theorem gen_counter_hit_unique {s t t' : ℕ} (ht : g (c g t) ∣ s) (ht' : g (c g t') ∣ s)
    (hD : Dg g t s = Dg g t' s) : t = t' := by
  by_contra hne
  wlog h : t < t' generalizing t t'
  · exact this ht' ht hD.symm (Ne.symm hne) (by omega)
  rw [Dg_split s h.le] at hD
  have : t' ∈ (Finset.Ico (t + 1) (t' + 1)).filter (fun j => g (c g j) ∣ s) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, ht'⟩
  have := Finset.card_pos.mpr ⟨t', this⟩
  omega

open Classical in
theorem gen_nonvalue_count_le {s n Y : ℕ} (hY : 1 ≤ Y) :
    ((Finset.Ioc Y (Dg g n s)).filter (fun y => ∀ m, c g m ≠ y)).card ≤ Eg g n s := by
  have hex : ∀ y ∈ (Finset.Ioc Y (Dg g n s)).filter (fun y => ∀ m, c g m ≠ y),
      ∃ t, 0 < t ∧ t ≤ n ∧ g (c g t) ∣ s ∧ Dg g t s = y := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hy
    have := Dg_zero_le (g := g) s
    exact gen_counter_hit_exists (Nat.zero_le n) (by omega) hy.1.2
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ (Finset.Ioc Y (Dg g n s)).filter (fun y => ∀ m, c g m ≠ y),
      τ y ∈ (Finset.range (n + 1)).filter (fun j => g (c g j) ∣ s ∧ g (c g j) ≠ s) := by
    intro y hy
    obtain ⟨_, h2, h3, h4⟩ := hτ y hy
    simp only [Finset.mem_filter] at hy
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, h3, fun hs => hy.2 (τ y + 1) ?_⟩
    rw [c_succ, hs, h4]
  have hinj : Set.InjOn τ ((Finset.Ioc Y (Dg g n s)).filter (fun y => ∀ m, c g m ≠ y) : Set ℕ) := by
    intro a ha b hb hab
    rw [← (hτ a ha).2.2.2, ← (hτ b hb).2.2.2, hab]
  exact Finset.card_le_card_of_injOn τ hmaps hinj

lemma coprime_count_blocks' (R k q : ℕ) :
    ((Finset.Ico k (k + R * q)).filter (fun x => R.Coprime x)).card = R.totient * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k + R * (q + 1) = (k + R * q) + R by ring]
    rw [← Finset.Ico_union_Ico_eq_Ico (by omega : k ≤ k + R * q) (by omega : k + R * q ≤ k + R * q + R),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, Nat.filter_coprime_Ico_eq_totient]
    ring

open Classical in
/-- **Generic density bound (C8 type).** -/
theorem gen_density_bound {R Y : ℕ} (hR : 0 < R) (hY : 1 ≤ Y)
    (hnon : ∀ m, Y < c g m → ¬ R.Coprime (c g m)) (n s : ℕ) :
    R.totient * (cocc g n s + Eg g n s) ≤ R * Eg g n s + R * R.totient + R.totient * Y := by
  set A := cocc g n s + Eg g n s
  have hD : Dg g n s = A := Dg_eq_cocc_add_Eg n s
  rcases Nat.lt_or_ge A (Y + 1) with hAY | hAY
  · -- small A
    have : R.totient * A ≤ R.totient * Y := Nat.mul_le_mul_left _ (by omega)
    omega
  set q := (A - Y) / R
  have hsub : (Finset.Ico (Y + 1) (Y + 1 + R * q)).filter (fun x => R.Coprime x) ⊆
      (Finset.Ioc Y (Dg g n s)).filter (fun y => ∀ m, c g m ≠ y) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have hRq : R * q ≤ A - Y := Nat.mul_div_le (A - Y) R
    refine ⟨⟨by omega, by omega⟩, fun m hm => ?_⟩
    exact hnon m (by omega) (hm ▸ hx.2)
  have h1 := Finset.card_le_card hsub
  rw [coprime_count_blocks'] at h1
  have h3 : R.totient * q ≤ Eg g n s := h1.trans (gen_nonvalue_count_le hY)
  have h4 : A - Y < R * (q + 1) := Nat.lt_mul_div_succ (A - Y) hR
  have hφR : R.totient ≤ R := Nat.totient_le R
  have h5 : R.totient * (A - Y) ≤ R * Eg g n s + R * R.totient := by
    calc R.totient * (A - Y) ≤ R.totient * (R * (q + 1)) := Nat.mul_le_mul_left _ h4.le
      _ = R * (R.totient * q) + R * R.totient := by ring
      _ ≤ R * Eg g n s + R * R.totient := by gcongr
  have h6 : R.totient * A = R.totient * (A - Y) + R.totient * Y := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

end FactorCounting.Gen
