import FactorCounting.RW.Final

/-!
# S.3: the depth-`k` world, and Theorem S, as instances of the relation world

* `depthRel k y z := y ∣ z ∧ Ω (z / y) ≤ k` is a divisor relation (reflexive, contained in `∣`), not
  transitive for any `k`.
* `depth k = RW.c (depthRel k) id`: `depth k 0 = 1`,
  `depth k (n+1) = #{j ≤ n : depth k j ∣ depth k n ∧ Ω (depth k n / depth k j) ≤ k}`
  (the simulator `compute/variants/var depth N 1 k`).
* `depth_recurs` (S.3): some value occurs infinitely often.
* `depth_cofinite` (S.3): every integer from some point on occurs.
* `depth_cofinite'`: the same for any sequence satisfying the recurrence (definition-free form).
* `c_dvd_eq`, `theoremS1'`: the instance `ρ = (∣)` is the class-map world `Gen.c`, and `rw_recurs`
  gives `Gen.TheoremS1` again.
-/

namespace FactorCounting.Depth

open FactorCounting.RW
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The depth-`k` relation. -/
def depthRel (k : ℕ) (y z : ℕ) : Prop := y ∣ z ∧ Ω (z / y) ≤ k

instance (k : ℕ) : DecidableRel (depthRel k) := fun y z => by unfold depthRel; infer_instance

instance (k : ℕ) : IsDivRel (depthRel k) where
  refl x := by
    refine ⟨dvd_rfl, ?_⟩
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [Nat.div_self hx]; simp
  dvd h := h.1

/-- The depth-`k` world. -/
def depth (k : ℕ) : ℕ → ℕ := RW.c (depthRel k) id

lemma depth_zero (k : ℕ) : depth k 0 = 1 := rfl

theorem depth_succ (k n : ℕ) :
    depth k (n + 1) =
      ((Finset.range (n + 1)).filter
        (fun j => depth k j ∣ depth k n ∧ Ω (depth k n / depth k j) ≤ k)).card := by
  unfold depth; rw [RW.c_succ]; rfl

lemma divMap_id : Gen.DivMap id := ⟨fun _ _ => dvd_rfl⟩

/-- **S.3 (recurrence).** In the depth-`k` world some value occurs infinitely often. -/
theorem depth_recurs (k : ℕ) : ∃ s, ∀ N, ∃ n > N, depth k n = s :=
  rw_recurs (depthRel k) id divMap_id

/-- **S.3.** In the depth-`k` world every integer from some point on occurs. -/
theorem depth_cofinite (k : ℕ) : ∃ K0, ∀ y ≥ K0, ∃ n, depth k n = y :=
  rw_cofinite (ρ := depthRel k) divMap_id

/-- Any sequence satisfying the depth-`k` recurrence is `depth k`. -/
theorem eq_depth {k : ℕ} {f : ℕ → ℕ} (h0 : f 0 = 1)
    (hs : ∀ n, f (n + 1) =
      ((Finset.range (n + 1)).filter (fun j => f j ∣ f n ∧ Ω (f n / f j) ≤ k)).card) :
    ∀ n, f n = depth k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [h0, depth_zero]
  · rw [hs, depth_succ]
    congr 1
    apply Finset.filter_congr
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ih j (by omega), ih n (by omega)]

/-- **S.3, definition-free form.** -/
theorem depth_cofinite' {k : ℕ} {f : ℕ → ℕ} (h0 : f 0 = 1)
    (hs : ∀ n, f (n + 1) =
      ((Finset.range (n + 1)).filter (fun j => f j ∣ f n ∧ Ω (f n / f j) ≤ k)).card) :
    ∃ K0, ∀ y ≥ K0, ∃ n, f n = y := by
  obtain ⟨K0, hK0⟩ := depth_cofinite k
  refine ⟨K0, fun y hy => ?_⟩
  obtain ⟨n, hn⟩ := hK0 y hy
  exact ⟨n, by rw [eq_depth h0 hs n, hn]⟩

/-! ### The instance `ρ = (∣)`: Theorem S again -/

theorem preG_dvd_eq (g : ℕ → ℕ) (n : ℕ) : RW.preG (· ∣ ·) g n = Gen.preG g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RW.preG, Gen.preG, ih]; rfl

theorem c_dvd_eq (g : ℕ → ℕ) : RW.c (· ∣ ·) g = Gen.c g :=
  funext fun n => by rw [RW.c, Gen.c, preG_dvd_eq]

/-- Theorem S for divisor maps, as the instance `ρ = (∣)` of `rw_recurs`. -/
theorem theoremS1' : Gen.TheoremS1 := by
  intro g hg
  obtain ⟨s, hs⟩ := rw_recurs (· ∣ ·) g hg
  exact ⟨s, fun N => by obtain ⟨n, hn, h⟩ := hs N; exact ⟨n, hn, by rw [← c_dvd_eq]; exact h⟩⟩

end FactorCounting.Depth
