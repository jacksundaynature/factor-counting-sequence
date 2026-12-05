import FactorCounting.Sqf.World

/-!
# A forbidden set of positive lower density, if 3 occurs finitely often (notes/06 §6.4(a)(ii)–(iii))

Assume `a n ≠ 3` for `n > T`. Put `I = {j ∈ [2, T] : a (j+1) = 3}` and `Q = ∏_{j ∈ I} e (a j)`.
* `not_coprime_of_ge_two`: for `n ≥ 2`, `e (a n)` is not coprime to `Q` (by `exists_three_witness`).
* `forbidden_not_value`: no `m ≥ 2` with `e m` coprime to `Q` is a term.
* `forbidden_density`: `D ≤ τ(Q) · (1 + #{m ∈ (1, D] : e m coprime to Q})` for `D ≥ 1`.
-/

namespace FactorCounting.Sqf

open Finset

/-- The modulus built from the (finitely many) times followed by a 3. -/
noncomputable def Qm (T : ℕ) : ℕ := ∏ j ∈ (Icc 2 T).filter (fun j => a (j + 1) = 3), e (a j)

lemma Qm_pos (T : ℕ) : 1 ≤ Qm T :=
  Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun j _ => (e_pos _).ne')

lemma one_lt_e_a {j : ℕ} (hj : 2 ≤ j) : 1 < e (a j) := by
  have h1 : e 1 < e (a j) := (e_lt_e le_rfl (a_pos j)).mpr (by
    have := a_ne_one hj; have := a_pos j; omega)
  rwa [e_one] at h1

theorem not_coprime_of_ge_two {T : ℕ} (hT : ∀ n > T, a n ≠ 3) {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nat.Coprime (e (a n)) (Qm T) := by
  obtain ⟨j, hj2, hjn, hjs, hj3⟩ := exists_three_witness hn
  have hjT : j + 1 ≤ T := by
    by_contra hc; exact hT (j + 1) (by omega) hj3
  have hmem : j ∈ (Icc 2 T).filter (fun j => a (j + 1) = 3) := by
    simp only [mem_filter, mem_Icc]; exact ⟨⟨hj2, by omega⟩, hj3⟩
  have hdQ : e (a j) ∣ Qm T := dvd_prod_of_mem _ hmem
  intro hcop
  have := Nat.eq_one_of_dvd_coprimes hcop hjs hdQ
  have := one_lt_e_a hj2
  omega

/-- No `m ≥ 2` with `e m` coprime to `Q` is a term. -/
theorem forbidden_not_value {T : ℕ} (hT : ∀ n > T, a n ≠ 3) {m : ℕ} (hm : 2 ≤ m)
    (hcop : Nat.Coprime (e m) (Qm T)) : ∀ n, a n ≠ m := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · have := (a_eq_one_iff n).mpr (by omega); omega
  · exact not_coprime_of_ge_two hT h (hn ▸ hcop)

/-- **Positive lower density on initial segments.** -/
theorem forbidden_density (T : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    D ≤ (Qm T).divisors.card *
      (1 + ((Ioc 1 D).filter (fun m => Nat.Coprime (e m) (Qm T))).card) := by
  have h := le_tau_mul_card_coprime (Qm_pos T) hD
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  have hsplit : (Icc 1 D).filter (fun m => Nat.Coprime (e m) (Qm T)) ⊆
      insert 1 ((Ioc 1 D).filter (fun m => Nat.Coprime (e m) (Qm T))) := by
    intro m hm
    simp only [mem_filter, mem_Icc] at hm
    simp only [mem_insert, mem_filter, mem_Ioc]
    rcases Nat.eq_or_lt_of_le hm.1.1 with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr ⟨⟨h1, hm.1.2⟩, hm.2⟩
  refine (card_le_card hsplit).trans ((card_insert_le _ _).trans ?_)
  omega

end FactorCounting.Sqf
