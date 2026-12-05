import FactorCounting.Sqf.Forbidden

/-!
# The rank lemma in the squarefree world (notes/06 §6.1 (R), §6.4(a)(iv))

The ranks `1, …, cnt n v` of the counter of `v` are hit exactly once each, at times `t ≤ n` with
`e (a t) ∣ e v`. If the time holding rank `r ≥ 2` carried `v` itself, then `a (t+1) = r` would be a term; so every
forbidden rank (`e r` coprime to `Q`) is held by a strictly smaller related value
(`RW.gen_nonvalue_count_le`). With `forbidden_density`:

* `cnt_le_rank`: if `a n ≠ 3` for `n > T`, then `cnt n v ≤ τ(Q) · (1 + E n v)` with
  `E n v = #{j ≤ n : e (a j) ∣ e v, a j ≠ v}`.
-/

namespace FactorCounting.Sqf

open Finset

/-- Events of strictly smaller related values. -/
noncomputable def Ev (n v : ℕ) : ℕ := RW.Eg sq id n v

lemma Ev_def (n v : ℕ) :
    Ev n v = ((range (n + 1)).filter (fun j => sq (a j) v ∧ a j ≠ v)).card := rfl

theorem cnt_le_rank {T : ℕ} (hT : ∀ n > T, a n ≠ 3) (n v : ℕ) :
    cnt n v ≤ (Qm T).divisors.card * (1 + Ev n v) := by
  classical
  set D := cnt n v
  rcases Nat.eq_zero_or_pos D with h0 | hD
  · rw [h0]; exact Nat.zero_le _
  have hdens := forbidden_density T (D := D) hD
  have hnon := RW.gen_nonvalue_count_le (ρ := sq) (g := id) (s := v) (n := n) (Y := 1) le_rfl
  have hsub : (Ioc 1 D).filter (fun m => Nat.Coprime (e m) (Qm T)) ⊆
      (Ioc 1 (RW.Dg sq id n v)).filter (fun y => ∀ m, RW.c sq id m ≠ y) := by
    intro m hm
    simp only [mem_filter, mem_Ioc] at hm ⊢
    exact ⟨hm.1, forbidden_not_value hT (by omega) hm.2⟩
  have := card_le_card hsub
  have h2 : ((Ioc 1 D).filter (fun m => Nat.Coprime (e m) (Qm T))).card ≤ Ev n v :=
    this.trans hnon
  exact hdens.trans (Nat.mul_le_mul_left _ (by omega))

end FactorCounting.Sqf
