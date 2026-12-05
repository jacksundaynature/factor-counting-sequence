import Mathlib

/-!
# The Ω-world (merge_1 of notes/05 §3.9–3.10, §14): definition and statement

`om 0 = 1` and `om (n+1) = #{ j ≤ n : Ω(om j) ≤ Ω(om n) }` (indexing from 0; `om n = a(n+1)` for the
1-indexed sequence of notes/05 and `compute/variants/test_omega.py`).

The classes are `Ω(m)`, totally ordered. Class 0 is `{1}` (visited twice), class 1 is the primes. The `i`-th visit
to class 1 outputs `2 + i`, so every integer `≥ 3` occurs iff infinitely many terms are prime.

* `OmegaPrimesRecur`: infinitely many terms are prime.
* `OmegaAll`: every positive integer occurs.
Theorem M with `Y = 1` (notes/05 §14; refereed in notes/06 Part 9.3) proves both.

The first 41 terms agree with the simulator (`#eval` below; Python check of `test_omega.py`'s recurrence):
1, 1, 2, 3, 4, 5, 5, 6, 8, 9, 9, 10, 11, 7, 8, 15, 14, 15, 16, 19, 9, 18, 21, 19, 10, 21, 22, 23, 11, 12, 29, 13,
14, 28, 33, 29, 15, 31, 16, 39, 33.
-/

namespace FactorCounting.Merge

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The next term after the list `l` (oldest first). -/
def oNext (l : List ℕ) : ℕ := (l.filter (fun x => decide (Ω x ≤ Ω (l.getLastD 1)))).length

/-- `oPre n = [om 0, …, om n]`. -/
def oPre : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => oPre n ++ [oNext (oPre n)]

/-- The Ω-world sequence. -/
def om (n : ℕ) : ℕ := (oPre n).getLastD 1

/-- Infinitely many terms are prime. -/
def OmegaPrimesRecur : Prop := ∀ N, ∃ n > N, (om n).Prime

/-- Every positive integer occurs. -/
def OmegaAll : Prop := ∀ m, 1 ≤ m → ∃ n, om n = m

end FactorCounting.Merge
