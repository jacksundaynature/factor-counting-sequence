import FactorCounting.Dichotomy
import FactorCounting.NotH2

/-!
# Statement-side audit (notes/07, notes/07 §10). Read-only checks; nothing here is used by the proof.

1. `F` agrees with the stored prefix `compute/data/f1e4.bin` (from compute/fc.c) on the first 150 terms
   (`#eval`), and kernel-checked (`decide`) on the first 30.
2. `Main` is literally "every positive integer m equals F n for some n".
3. OEIS A124056 (offset 1): a(1) = 1, a(n) = #{1 ≤ i ≤ n-1 : a(i) ∣ a(n-1)}. With a(n) = F (n-1)
   the recurrences agree (`oeis_recurrence`), so Main ↔ "every positive integer occurs in A124056".
-/

namespace FactorCounting.Audit
open FactorCounting

/-- The stored prefix (150 terms). -/
def stored : List ℕ := [1,1,2,3,3,4,4,5,3,5,4,6,7,3,6,9,7,4,7,5,5,6,10,8,8,9,8,10,9,9,10,10,11,3,7,6,12,17,3,8,11,4,8,13,3,9,14,8,14,9,15,14,10,12,21,14,11,5,7,7,8,15,16,16,17,4,9,16,19,3,10,14,14,15,18,23,3,11,6,17,5,8,17,6,18,27,19,4,10,16,22,8,19,5,9,19,6,19,7,9,20,25,10,18,31,3,12,30,39,14,17,7,10,19,8,20,28,26,5,10,21,22,9,22,10,22,11,7,11,8,21,24,42,40,43,3,13,4,11,9,24,45,36,47,3,14,20,33,22,15]

#eval (pre 149 == stored)
#eval (pre 149).length

/-- Kernel-checked first 30 terms. -/
theorem prefix30 : pre 29 = [1,1,2,3,3,4,4,5,3,5,4,6,7,3,6,9,7,4,7,5,5,6,10,8,8,9,8,10,9,9] := by
  decide

/-- The defining recurrence in OEIS form: `F (n+1) = #{j ≤ n : F j ∣ F n}`. -/
theorem oeis_recurrence (n : ℕ) :
    F (n + 1) = ((Finset.range (n + 1)).filter (fun j => F j ∣ F n)).card := F_succ n

theorem F_zero' : F 0 = 1 := F_zero

/-- `Main` unfolds to the literal statement. -/
theorem main_iff : Main ↔ ∀ m : ℕ, 1 ≤ m → ∃ n, F n = m := Iff.rfl

/-- OEIS A124056 DATA (%S/%T/%U lines, offset 1), fetched 2026-12-05. -/
def oeisData : List ℕ := [1,1,2,3,3,4,4,5,3,5,4,6,7,3,6,9,7,4,7,5,5,6,10,8,8,9,8,10,9,9,10,10,11,3,7,6,12,17,3,8,11,4,8,13,3,9,14,8,14,9,15,14,10,12,21,14,11,5,7,7,8,15,16,16,17,4,9,16,19,3,10,14,14,15,18,23,3,11,6,17,5,8,17,6,18,27,19]

#eval (pre (oeisData.length - 1) == oeisData)
#eval oeisData.length

end FactorCounting.Audit
