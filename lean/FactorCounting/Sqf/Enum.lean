import Mathlib

/-!
# The squarefree enumeration (notes/06 §6.4(a))

`e m` = the `m`-th squarefree number, 1-based: `e 1 = 1, e 2 = 2, e 3 = 3, e 4 = 5, …` (and `e 0 = 1`).

* `e_sqf`, `e_lt_e` (strictly increasing on `m ≥ 1`), `e_inj`, `e_surj` (every squarefree number is some `e m`).
* `card_filter_e`: for any predicate `P`, `#{m ∈ [1, D] : P (e m)} = #{s ∈ [1, e D] : s squarefree, P s}`.
* `le_tau_mul_card_coprime` (density without Möbius): `D ≤ τ(Q) · #{m ∈ [1, D] : e m coprime to Q}` for `Q ≥ 1`.
  Each squarefree `s` factors as `gcd(s, Q) · b` with `b` squarefree and coprime to `Q`.
-/

namespace FactorCounting.Sqf

open Finset

lemma sqf_infinite : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
  Nat.infinite_setOf_prime.mono fun _ hp => (show Nat.Prime _ from hp).prime.squarefree

/-- The `m`-th squarefree number (1-based). -/
noncomputable def e (m : ℕ) : ℕ := Nat.nth Squarefree (m - 1)

lemma e_sqf (m : ℕ) : Squarefree (e m) := Nat.nth_mem_of_infinite sqf_infinite _

lemma e_pos (m : ℕ) : 0 < e m := Nat.pos_of_ne_zero (e_sqf m).ne_zero

lemma e_lt_e {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : e m < e n ↔ m < n := by
  unfold e; rw [Nat.nth_lt_nth sqf_infinite]; omega

lemma e_le_e {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : e m ≤ e n ↔ m ≤ n := by
  rw [← not_lt, ← not_lt, e_lt_e hn hm]

lemma e_inj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : e m = e n) : m = n := by
  have h1 := (e_le_e hm hn).mp h.le
  have h2 := (e_le_e hn hm).mp h.ge
  omega

lemma e_surj {s : ℕ} (hs : Squarefree s) : e (Nat.count Squarefree s + 1) = s := by
  unfold e; simp only [Nat.add_sub_cancel]; exact Nat.nth_count hs

lemma e_one : e 1 = 1 := by
  have := e_surj (s := 1) squarefree_one
  simpa [Nat.count_succ] using this

lemma e_two : e 2 = 2 := by
  have := e_surj (s := 2) (Irreducible.squarefree Nat.prime_two)
  simpa [Nat.count_succ] using this

lemma e_three : e 3 = 3 := by
  have := e_surj (s := 3) (Irreducible.squarefree Nat.prime_three)
  simpa [Nat.count_succ, Irreducible.squarefree Nat.prime_two] using this

lemma e_zero : e 0 = 1 := by
  have := e_one; unfold e at this ⊢; simpa using this

lemma le_e (m : ℕ) : m ≤ e m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  · induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [e_one]
      · have := (e_lt_e hk (by omega : 1 ≤ k + 1)).mpr (by omega)
        have := ih hk
        omega

/-- Transfer of counts through the enumeration. -/
theorem card_filter_e (P : ℕ → Prop) [DecidablePred P] {D : ℕ} (hD : 1 ≤ D) :
    ((Icc 1 D).filter (fun m => P (e m))).card =
      ((Icc 1 (e D)).filter (fun s => Squarefree s ∧ P s)).card := by
  rw [← card_image_of_injOn (f := e) (s := (Icc 1 D).filter (fun m => P (e m)))]
  · congr 1
    ext s
    simp only [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨m, ⟨⟨hm1, hmD⟩, hP⟩, rfl⟩
      exact ⟨⟨(e_pos m), (e_le_e hm1 hD).mpr hmD⟩, e_sqf m, hP⟩
    · rintro ⟨⟨hs1, hsD⟩, hsq, hP⟩
      refine ⟨Nat.count Squarefree s + 1, ⟨⟨by omega, ?_⟩, by rw [e_surj hsq]; exact hP⟩, e_surj hsq⟩
      rw [← e_le_e (by omega) hD, e_surj hsq]; exact hsD
  · intro a ha b hb hab
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    exact e_inj ha.1.1 hb.1.1 hab


/-- **Density without Möbius.** For `Q ≥ 1`: `D ≤ τ(Q) · #{m ∈ [1, D] : e m coprime to Q}`. -/
theorem le_tau_mul_card_coprime {Q : ℕ} (hQ : 1 ≤ Q) {D : ℕ} (hD : 1 ≤ D) :
    D ≤ Q.divisors.card * ((Icc 1 D).filter (fun m => Nat.Coprime (e m) Q)).card := by
  classical
  have h1 : ((Icc 1 D).filter (fun _ => True)).card = D := by simp
  have hall := card_filter_e (fun _ => True) hD
  have hcop := card_filter_e (fun s => Nat.Coprime s Q) hD
  simp only [and_true] at hall
  rw [h1] at hall
  rw [hcop, ← card_product]
  refine (le_of_eq hall).trans ?_
  -- injection s ↦ (gcd s Q, s / gcd s Q)
  refine card_le_card_of_injOn (fun s => (Nat.gcd s Q, s / Nat.gcd s Q)) ?_ ?_
  · intro s hs
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hs
    obtain ⟨⟨hs1, hsD⟩, hsq⟩ := hs
    have hg : Nat.gcd s Q ∣ s := Nat.gcd_dvd_left s Q
    obtain ⟨b, hb⟩ := hg
    have hgpos : 0 < Nat.gcd s Q := Nat.gcd_pos_of_pos_left _ (by omega)
    have hbdef : s / Nat.gcd s Q = b :=
      Nat.div_eq_of_eq_mul_left hgpos (hb.trans (mul_comm _ _))
    simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors, mem_filter, mem_Icc]
    refine ⟨⟨Nat.gcd_dvd_right s Q, by omega⟩, ?_⟩
    rw [hbdef]
    have hsq' : Squarefree (Nat.gcd s Q * b) := (congrArg Squarefree hb).mp hsq
    have hbpos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · rw [h0, mul_zero] at hb; omega
      · exact h0
    have hbs : b ≤ s :=
      (Nat.le_mul_of_pos_left b hgpos).trans (le_of_eq hb.symm)
    refine ⟨⟨by omega, by omega⟩, (Nat.squarefree_mul_iff.mp hsq').2.2, ?_⟩
    -- b is coprime to Q: a common prime would divide gcd s Q and b, contradicting squarefreeness
    rw [Nat.coprime_comm, Nat.Coprime]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpQ : p ∣ Q := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpb : p ∣ b := hpd.trans (Nat.gcd_dvd_right _ _)
    have hps : p ∣ s := (Dvd.dvd.mul_left hpb _).trans (dvd_of_eq hb.symm)
    have hpg : p ∣ Nat.gcd s Q := Nat.dvd_gcd hps hpQ
    have hcop := (Nat.squarefree_mul_iff.mp hsq').1
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpg hpb)
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    calc x = x / Nat.gcd x Q * Nat.gcd x Q := (Nat.div_mul_cancel (Nat.gcd_dvd_left x Q)).symm
      _ = y / Nat.gcd y Q * Nat.gcd y Q := by rw [hxy.2, hxy.1]
      _ = y := Nat.div_mul_cancel (Nat.gcd_dvd_left y Q)

end FactorCounting.Sqf
