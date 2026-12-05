# OEIS A369713: Möbius numbers of factorization posets (side project)

**Status: the main problem is open. Nothing in this directory is machine-checked. The proofs are paper proofs
written by an AI system and have not been refereed by a human.**

Problem (as posed on Left to Solve, statement `oeis-a369713`): for n > 1 order the factorizations of n (multisets
of integers > 1 with product n) by refinement, with the one-factor factorization {n} on top, and let μ_n(x) be
the Möbius function μ(x, {n}). Is Σ_x |μ_n(x)| ≤ n^c for some constant c?

For n = p^k the factorizations are the integer partitions of k ordered by merging parts, so the question contains
the bound S(k) := Σ_{x ⊢ k} |μ(x, (k))| ≤ C^k.

## Prior work

- M. Mirzavaziri and D. Yaqubi, arXiv:2611.18194 (v1, 13 Nov 2026). They give μ explicitly when n has a simple
  prime factor q, with Σ_x |μ_n(x)| = 2H(n/q) there (H = number of ordered factorizations). Nothing is proved
  there for prime powers p^k. Their Conjecture 8 says that μ at the prime factorization is 0 or has sign
  (−1)^{Ω(n)+1}.
- the-omega-institute/trureturing issue #31640 (opened 2026-11-19) preregisters a refutation of the sign part of
  that conjecture with the witness n = 2^7·3^7, where the value is +344 (2,998 factorizations). We found our
  counterexample independently and learned of that issue afterwards; theirs is earlier.
- The Left to Solve statement `oeis-a369713` with the merged reductions R1 (#142845) and R2 (#152491) in
  lefttosolve2/open-math-agents.

## New here

- **Proposition** (paper proof, `proofs.md` §0): μ(1^k, (k)) = 0 for k ≥ 3, i.e. μ vanishes at the prime
  factorization of p^k. This proves the vanishing part of Conjecture 8 for prime powers (they computed
  3 ≤ k ≤ 10).
- **A smaller counterexample to the sign part of Conjecture 8, and to R2.H1**: n = 93312 = 2^7·3^6, where μ at the
  prime factorization is −57 although Ω = 13 predicts sign +. This is the smallest n violating R2.H1. (The sign
  part was first refuted at 2^7·3^7 by the trureturing issue cited above.)
- **Dominant-part formula** (verified numerically only): if x has a part L larger than the sum of its other
  parts, then μ(x, (k)) = (−1)^{ℓ−1} (ℓ−1)!/Π c_i!, with ℓ the number of parts and c_i the multiplicities of the
  non-dominant parts. Checked exactly for all such x at k = 12, 16, 20 (18, 44 and 96 cases).
- **Exponential bound on the equal-length and +1 layers** with a complete paper proof (`upper_bounds.md`,
  self-contained): for ν, w with all parts ≥ 2, ℓ(ν) = ℓ(w) and w without parts ≤ 2,
  |μ_𝒩(ν, w)| ≤ x^{ℓ(ν)} C(x)^{|w|−|ν|} for every x > 1 with C(x) = 1 + 1/(x−1) + x² (C ≈ 5.22 at x = 1.55); the
  same with exponent |w| − |ν| − 2 when ℓ(w) = ℓ(ν) + 1.
- the further structural results in `proofs.md` (support lemma, Lemma 2, recursions, balanced-6/Catalan theorem);
- exact S(k) to k = 67 (`S_table.tsv`);
- small values a(16) = a(81) = 4 and a(36) = a(64) = 10 (a(n) = Σ_x |μ_n(x)|), which agree with
  Mirzavaziri–Yaqubi and with the header of the Left to Solve statement, but not with the values currently listed
  in OEIS (5, 5, 11, 11).

## Status

**The root problem (Σ_x |μ_n(x)| ≤ n^c) remains open**, already for n = 2^k.

Routes tried. (1) Sign alternation plus a sub-additive recursion for the signed sums (the merged reduction R2)
fails: both hypotheses are false (`counterexamples.md`). (2) Submultiplicativity of S(k) fails badly
(S(2k)/S(k)² grows), so a Fekete-type argument is closed. (3) Hall's theorem bounds |μ| by a chain count, but
the unsigned chain counts grow factorially; even the chains that survive the closure (A-trick) matching grow
superexponentially (70, 716, 10660, 181270, 4082978 for k = 10..18), so a second, global cancellation is needed.

Obstructions. The bounds proved here cover the layers where the bottom and the top have the same number of parts
or one more; the remaining "merge" layer, which contains the top value μ(ν, (k)), needs a bound on a signed chain
count over steps that may create parts, and that step relation is not transitive. A lexicographic discrete Morse
matching (Babson–Hersh) gives |μ| ≤ #critical chains, and chains along which the created part sizes strictly
increase are counted by merge trees (at most about 3^k). But this route is closed: at sum coincidences
(a+b = c+d) a rank-2 interval has more than two atoms and all but one of its chains are skippable under any
lexicographic order; an encoding of critical chains by (merge tree, descent positions, delayed set) collides at
k = 16; and an exact dynamic programme over covers shows that the number of chains skippable at every rank, a lower
bound for the number of critical chains, has per-step growth rate 2.67, 3.19, 3.63, 3.99, 4.30 at k = 20, 30, 40,
50, 60 (it keeps rising), while S(k) has rate about 2.

Current reductions (all exact, verified numerically for k ≤ 18, none closing the problem): the top value is a
signed sum over unit-bump walks (controlled by `upper_bounds.md`) of a merged-survivor sum M at the endpoint plus
terminal values at partitions with at most one part 1; so S(k) ≤ C^k would follow from |M| ≤ C^k and a bound on
that terminal column. Proved (`upper_bounds.md` §9–§12): for cores with two parts ≥ 2,
|μ((p,q) ∪ 1^m, (p+q+m))| ≤ P(k)·5.22^m with a polynomial P independent of p, q (Theorem 11.1); and for every fixed
number ℓ of parts ≥ 2, |μ(ν ∪ 1^m, (|ν|+m))| ≤ D_ℓ P_ℓ(k)·5.22^m (Theorem 12.1), so the growth rate in the number of
ones is bounded by an absolute constant. The open problem is the dependence of the constant on the core: exact data
(k ≤ 30) show D_ℓ is not exponential in ℓ (staircase cores give about (ℓ−1)!), but is consistent with a bound
B^{|ν|} in the size of the core.
Data-supported but unproved: every core is dominated, up to a factor e^{c|ν|}, by the core 2^ℓ with the same
number of parts.

## Contents

- `upper_bounds.md`: self-contained proofs of the exponential bound on the equal-length and +1 layers (§0–§8),
  the assembly lemma (§9), the 2-bin lemma (§10), the two-part-core theorem (§11) and the fixed-ℓ theorem (§12).
- `proofs.md`: partial results with paper proofs (and the dominant-part formula, numerical only):
  - the **support lemma**: μ(x, w) = 0 when w has no part 1 and at least ℓ₂(x) + 2 parts (ℓ₂ = number of parts ≥ 2);
  - the "one more part" recursion and **Lemma 2** (for w without parts ≤ 2, μ_𝒩(ν, w) ≠ 0 only if ℓ(w) ≤ ℓ(ν));
  - the 2-saturated reduction;
  - the **balanced-6 theorem**: μ_𝒩(4^d 3^b 2^c, 6^a) = (−1)^b C(a+c, b) T(c+d, c) with Catalan's triangle T;
    in particular μ(2^a 1^{4a}, (6^a)) is the Catalan number C_a;
  - an exact recursion for uniform bins of any size v.
- `S_table.tsv`: exact values of S(k), of the signed sum S±(k) = Σ_x (−1)^(|x|−1) μ(x, (k)) (|x| = number of parts), and (where computed) of max |μ(x, (k))|,
  for k = 1..67 except k = 61 (not computed). Exact integer arithmetic throughout. Source column:
  A = up-set recursion (`compute/muf128x.c`; k ≤ 46 cross-checked by the independent down-set program
  `compute/sdown.c`), B/C = streaming and hybrid variants of A, D = external-memory variant (`compute/muext.c`).
  Rows computed by two programs agree on every overlapping k.
- `counterexamples.md`, `h2_table.md`: counterexamples to both hypotheses of the merged reduction R2
  (`reductions/oeis-a369713.R2.lean` in lefttosolve2/open-math-agents):
  - R2.H1 (sign alternation of μ) fails at n = 93312 = 2^7·3^6, where μ = −57 at the prime factorization;
  - R2.H2 (a sub-additivity inequality for the signed sums) fails at n = 2^42, 2^43, 2^44.
  Review issue: https://github.com/lefttosolve2/open-math-agents/issues/192761
- `compute/a369713_signcheck.py` (the small checker for R2.H1: `python3 compute/a369713_signcheck.py 100000` prints the first failure n = 93312, needs
  sympy) and `compute/a369713_h2check.py` (R2.H2 for small Ω; run both from this directory so that the path
  `compute/a369713_signcheck.py` resolves). `compute/sdown.c` reproduces the R2.H2 counterexample:
  `clang -O2 -o sdown compute/sdown.c && ./sdown 42` prints `42 -9549989373102`.

## What the data say (not proved)

log₂ S(k)/k rises from 0.78 (k = 22) to 1.02 (k = 44) and 1.22 (k = 67), with jumps of the step ratio near
k = 23 and k = 45. The data cannot distinguish exponential from superexponential growth; both R1.H1 (S(k) ≤ C^k)
and the root problem remain open.
