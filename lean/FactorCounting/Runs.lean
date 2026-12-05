import FactorCounting.NotH2

/-!
# Runs of consecutive successors and the run bound under NOT-H2

* `run_values`: between two occurrences `a ≤ b` of `v` with no proper divisor of `v` occurring in
  `(a, b]`, every integer in `[F (a+1), F (b+1)]` is a term (the successors form a run).
* `minimal_le`: under NOT-H2 the minimal values (values `≥ 2` with no value `d`, `1 < d`, properly
  dividing them) are bounded (their first occurrences are followed by 3).
* `small_divisor`: under NOT-H2 there is `B` such that every value `≥ 2` has a divisor in `[2, B]`.
* `no_value_one_mod`: hence there is `P ≥ 2` such that no value `x ≥ 2` has `x % P = 1`.
* `run_bound`: under NOT-H2 every such run has fewer than `P` elements; equivalently a value occurs
  fewer than `P - 1` additional times while its proper divisors are absent (`occ_run_bound`).
(This is the run bound of notes/04 §3.2, with the Jacobsthal constant replaced by `P = (B+2)!`.)
-/

namespace FactorCounting

theorem run_values {a v : ℕ} (ha : F a = v) :
    ∀ b, a ≤ b → F b = v → (∀ j, a < j → j ≤ b → F j ∣ v → F j = v) →
    ∀ c, F (a + 1) ≤ c → c ≤ F (b + 1) → ∃ n, F n = c := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hab hb hfree c hc1 hc2
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨a + 1, by omega⟩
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
    · exact ⟨b + 1, hc.symm⟩
    · exact ih b' hb'mem.1.2 hb'mem.1.1 hb'mem.2 (fun j h1 h2 h3 => hfree j h1 (by omega) h3)
        c hc1 (by omega)

/-- A value `w ≥ 2` none of whose proper divisors `> 1` is a value. -/
def IsMinimalValue (w : ℕ) : Prop :=
  (∃ t, F t = w) ∧ 2 ≤ w ∧ ∀ j, F j ∣ w → F j = 1 ∨ F j = w

lemma minimal_le (h : NotH2) : ∃ B, ∀ w, IsMinimalValue w → w ≤ B := by
  obtain ⟨N, hN⟩ := h 3
  refine ⟨N, fun w ⟨⟨t0, ht0⟩, hw2, hmin⟩ => ?_⟩
  classical
  have ex : ∃ t, F t = w := ⟨t0, ht0⟩
  have ft : F (Nat.find ex) = w := Nat.find_spec ex
  have ht2 : 2 ≤ Nat.find ex := by
    by_contra hlt
    rcases (show Nat.find ex = 0 ∨ Nat.find ex = 1 by omega) with h0 | h0
    · rw [h0, F_zero] at ft; omega
    · rw [h0, F_one] at ft; omega
  have h3 : F (Nat.find ex + 1) = 3 := first_primitive_three ht2 ft
    (fun j hj hd => (hmin j hd).resolve_right (Nat.find_min ex hj))
  have : Nat.find ex + 1 ≤ N := by
    by_contra hc
    exact hN (Nat.find ex + 1) (by omega) h3
  have := F_le (Nat.find ex)
  omega

lemma small_divisor (h : NotH2) :
    ∃ B, ∀ v, (∃ t, F t = v) → 2 ≤ v → ∃ e, 2 ≤ e ∧ e ≤ B ∧ e ∣ v := by
  obtain ⟨B, hB⟩ := minimal_le h
  refine ⟨B, fun v => ?_⟩
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv hv2
  by_cases hm : ∀ j, F j ∣ v → F j = 1 ∨ F j = v
  · exact ⟨v, hv2, hB v ⟨hv, hv2, hm⟩, dvd_rfl⟩
  · push Not at hm
    obtain ⟨j, hjd, hj1, hjv⟩ := hm
    have hpos : 0 < F j := F_pos j
    have hlt : F j < v := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hjd) hjv
    obtain ⟨e, he2, heB, hed⟩ := ih (F j) hlt ⟨j, rfl⟩ (by omega)
    exact ⟨e, he2, heB, hed.trans hjd⟩

lemma no_value_one_mod (h : NotH2) :
    ∃ P, 2 ≤ P ∧ ∀ n, 2 ≤ F n → F n % P ≠ 1 := by
  obtain ⟨B, hB⟩ := small_divisor h
  refine ⟨(B + 2).factorial, ?_, fun n hx2 hmod => ?_⟩
  · have := Nat.self_le_factorial (B + 2); omega
  obtain ⟨e, he2, heB, hed⟩ := hB (F n) ⟨n, rfl⟩ hx2
  have h1 : e ∣ (B + 2).factorial := Nat.dvd_factorial (by omega) (by omega)
  have h2 : e ∣ F n % (B + 2).factorial := (Nat.dvd_mod_iff h1).mpr hed
  rw [hmod] at h2
  have := Nat.le_of_dvd one_pos h2
  omega

/-- **Run bound.** Under NOT-H2 there is `P` such that any run of consecutive successors (two
occurrences `a ≤ b` of `v`, no proper divisor of `v` in between) spans fewer than `P - 1`. -/
theorem run_bound (h : NotH2) : ∃ P, 2 ≤ P ∧ ∀ a b v, 1 ≤ a → a ≤ b → F a = v → F b = v →
    (∀ j, a < j → j ≤ b → F j ∣ v → F j = v) → F (b + 1) + 1 < F (a + 1) + P := by
  obtain ⟨P, hP2, hP⟩ := no_value_one_mod h
  refine ⟨P, hP2, fun a b v ha1 hab ha hb hfree => ?_⟩
  by_contra hcon
  push Not at hcon
  set s := F (a + 1) with hs
  have hs2 : 2 ≤ s := two_le_F (by omega)
  obtain ⟨q, r, hr, hqr⟩ : ∃ q r, r < P ∧ P * q + r = s - 1 + (P - 1) :=
    ⟨(s - 1 + (P - 1)) / P, (s - 1 + (P - 1)) % P, Nat.mod_lt _ (by omega), Nat.div_add_mod _ _⟩
  set y := P * q with hy
  have hx1 : (y + 1) % P = 1 := by
    rw [hy, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨n, hn⟩ := run_values ha b hab hb hfree (y + 1) (by omega) (by omega)
  exact hP n (by omega) (hn ▸ hx1)

/-- Under NOT-H2, a value occurs fewer than `P - 1` more times while none of its proper divisors
occurs. -/
theorem occ_run_bound (h : NotH2) : ∃ P, 2 ≤ P ∧ ∀ a b v, 1 ≤ a → a ≤ b → F a = v → F b = v →
    (∀ j, a < j → j ≤ b → F j ∣ v → F j = v) → occ b v + 1 < occ a v + P := by
  obtain ⟨P, hP2, hP⟩ := run_bound h
  refine ⟨P, hP2, fun a b v ha1 hab ha hb hfree => ?_⟩
  have h1 := hP a b v ha1 hab ha hb hfree
  have h2 := freeze hab ha hb hfree
  omega

end FactorCounting
