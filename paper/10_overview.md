> Public-export note: these are working notes written by AI instances. "Refereed" in them means checked by
> a second AI instance, not by a human referee. The top-level README gives the current status of each result.

# 10 — Overview: what this project established (notes/05, 2026-12-05)

**Status tags.**
- **[Lean]**: machine-checked in `lean/FactorCounting`. No `sorry` anywhere in the library (grep, 2026-12-05). The
  axioms are propext, Classical.choice and Quot.sound, checked by `#print axioms` in `lean/AxCheck/*.lean`.
- **[refereed]**: written proof checked by an independent second reader.
- **[own proof]**: written, not refereed.
- **[numerical]**: exact computation.
- **unverified**: I could not confirm the status from the files.

Theorem names were checked by grep in the Lean sources. Paper-level details are in notes/08_paper.md (notes/04's,
§10 table and §12). Lean paths below are relative to `lean/FactorCounting/`.

## 1. The original sequence A124056

The sequence: F(0) = 1, F(n+1) = #{j ≤ n : F(j) ∣ F(n)}.

### Main theorem: every positive integer occurs [Lean]

**Prior proof.** the-omega-institute/trureturing.
- Issue 31349 is open; it preregisters MO376929/MO515669.
- PR 31463, "freeze full positive-integer occurrence", was merged on 2026-11-18.

**Ours.** An independent proof (08_paper.md, with a comparison in §10A). It is machine-checked by three routes:
- `MainTheorem.main` (MainTheorem.lean; also `every_positive_integer_appears`, `official`);
- `FinalL.main_L`, the paper's parameter family;
- `main_of_classMaps` (ClassFinal.lean), the instance g = id of Theorem S, §2.

**Left to Solve.** The single file `proofs/mo-376929.lean` is open PR 192549. The PR state was checked by gh on
2026-12-05: open, not merged.

### MathOverflow question (3), density of values

| statement | status | location |
|---|---|---|
| occ_N(v) = o(N) for every v | [Lean] | `density_zero` (DensityZero.lean); `occ_le_few'` (DensityAll.lean) |
| occ_N(3) ≤ π(N) + √N + 1 (D3; also the π(N+1) form) | [Lean] | `occ_three_le`, `occ_three_le'` (DensityThree.lean) |
| D-eff2: occ_N(v) ≪_v N (log log N)^{v−2}/log N | [refereed] (06 Part 11.1, after a count fix); conditional on H″, i.e. on (FL) | 05_variants §17. Lean: the weaker rate with exponent v−1 is machine-checked (`Rate.occ_rate`, DensityRate.lean) |

### Effectivity, i.e. the growth of m3(N) = occ_N(3) and the frontier

**Tower-type bounds** [Lean]: `next_three_explicit`, `first_occurrence_explicit` (Effective.lean).

**Quasi-polynomial bounds** [Lean], using the elementary Brun sieve `NT.brun_lower` (NT/BrunSieve.lean):
- `QP.m3_quasipoly`: m3(N) ≥ N^{c/(log log N)²} (EffectiveQP.lean);
- `first_occurrence_quasipoly` and `frontier_quasipoly` (EffectiveQPCor.lean). Explicit threshold:
  N ≥ 2^(2^1626+400).

**Theorem H″ with the Fundamental Lemma (FL)**: m3(N) ≥ N^{c/log log N}. [refereed] (06 Part 9, 05 §17). Its
elementary parts are [Lean] (`localised_*`, Localised.lean); (FL) itself is cited.

**Sandwich:**

  N^{c/(log log N)²} [Lean] , N^{c/log log N} [refereed]  ≤  m3(N)  ≤  π(N+1) + √N + 1 [Lean]

The data give m3 ≈ N/(log N)^4 [numerical]. A power N^c is out of reach of the method: the window recursion forces
T^{Θ(log log T)} (04 §31.9; 06 Parts 10, 12).

### MathOverflow question (2), the growth of M_n = max_{j<n} F(j): open

What is known:
- √(n−1) ≤ M_n ≤ n;
- M_n ≥ X_f(n) ≥ n^{c/log log n} [refereed].

The obstructions (06 Parts 8 and 12; 04 §31.5–31.6):
- **(UM) uniform multiplicity.** max_v occ_N(v) = o(N) is proved only on v ≤ V(N) → ∞ (Theorem U, [refereed]). It
  could not beat the exponent 1/2 anyway, because max occ = m3 ≫ N^{1/2}.
- **(MI) → (L2-3).** This is a localised landing comparison: #landings on d·q with q unseen ≤ T^{O(1)}(1 + #3s in
  the window). It is as hard as the frontier problem.
- **q² > M.** This needs an upper bound on M relative to the frontier, which is again circular.

## 2. The worlds (variants of the recurrence)

| world | result | status | location |
|---|---|---|---|
| any class map g with g(m) ∣ m | Theorem S: some class recurs; every large integer occurs | [Lean] | `theoremS1`, `theoremS`, `cofinite_of_classMap` (ClassFinal.lean, ClassAllAppear.lean) |
| proj_S, any set S of primes missing some prime | every positive integer occurs | [Lean] | `projSet_all_appear` (ClassProjSet.lean); finite S also `projS_all_appear` (ProjSMain.lean, bootstrap §3.3) |
| radical inclusion | every positive integer occurs | [Lean] | `rad_all_appear` (ClassAllAppear.lean) |
| relation world (ρ ⊆ ∣, reflexive, not transitive) | some class recurs; every large integer occurs | [Lean] | `RW.rw_recurs`, `RW.rw_cofinite` (RW/Final.lean) |
| depth-k divisibility (S.3) | the same | [Lean] | `Depth.depth_recurs`, `Depth.depth_cofinite`, `Depth.depth_cofinite'` (definition-free form); `Depth.theoremS1'` re-derives Theorem S as the instance ρ = ∣ (Depth/Main.lean, 691d9a8) |
| Ω-world = merge_1 | every positive integer occurs | [Lean] (notes/04) | `Merge.omega_primes_recur`, `Merge.omega_all` (Merge/OmegaMain.lean) |
| heap-ancestor tree | no value recurs (T) and every value occurs (T2) | [Lean] (notes/07) | `Tree.no_recurrence` (Tree/NoRecurrence.lean), `Tree.every_value_occurs` (Tree/AllAppear.lean) |
| bootstrap §3.5 | | [refereed] | 08b_scope §3 |
| squarefree enumeration | every positive integer occurs | [Lean] (the theory notes; axioms re-checked by me on 2026-12-05) and [refereed] (05 §13.2; changed steps 05 §13.2′) | `Sqf.sqf_theoremA`, `Sqf.three_recurs`, `Sqf.sqf_all_appear`, `Sqf.sqf_all_appear'` (definition-free form) (Sqf/Weight.lean, Sqf/Main.lean) |
| merge_Y, general Y | every positive integer occurs | [refereed] (06 Part 9.3); the Lean proof is only for Y = 1 | 05 §14 |

**Open worlds, with the named gaps (08b §6, 05 §15–16):**
- **a(j) ∣ 2a(n).**
  - The relation is not transitive, and the multiplicity recursion is cyclic within {2^i u}, which costs
    N^{log₂(J+1)}.
  - Gap (a) needs a frontier/landing statement.
  - True on the data (renewal value 4).
- **Bits (Boolean lattice).** Down-sets need weight v^{Θ(log log v)}.
- **gcd > 1.** The successor sums over all multiples of the prime factors, so it is not a down-set count.

## 3. The empirical theory in ten lines [numerical / model; 02_data, 06_model]

1. Exact data to 1e10: m3 ≈ N/(log N)^4; M ≈ N^{0.9}; M/X_f ≈ 5.3 (stationary).
2. 3 is the most frequent value for 130 ≤ n ≤ 1e9. occ(v)/occ(3) = 1, .841, .767, .719, …, stationary to ±1%.
3. Above the frontier, multiplicities are exactly Poisson(Λ(y/X_f)), the same for primes and composites
   ("Poisson-blindness").
4. A landing law plus Poisson-blindness predict G(k) = .8263/.7413/.6456. The data give .8264/.7416/.6467.
5. The 2q path formula gives c(4) = .8409 and c(5) = .7653. The data give .8396 and .7654.
6. The closed mean-field system (04 §18.5) has no fitted parameter. Its only arithmetic input is "terms are random
   integers with respect to divisibility by d ≤ 3000".
7. Started from the true prefix at 1e8, it predicts m3 at 1e10 within 1.3% and X_f within 4%.
8. It explains the polylog growth N/m3 ≈ (log N)^{4–4.5}: the exponent is 1 + the local tail slope of the count law.
9. Conspiracy world: blocking new minimal values requires intervening at about 100% of discoveries.
10. Falsifiable prediction for 1e11 (06 §2.6): m3 = 2.88e7 ± 3%, X_f ≈ 2.6e8, D ≈ 5.5e8. The 1e11 run (02 §19) gave m3 = 28,844,936, X_f = 251,292,694, D = 550,618,952.

## 5. The reusable Lean library

All modules are under `lean/FactorCounting/`. Line counts are as of 2026-12-05. Authorship is given only where a
note credits it; otherwise "unverified".

| module(s) | proves | lines | author role |
|---|---|---|---|
| Basic, Distinct, Counter, Dichotomy, NotH2, Runs, Multiplicity, TheoremA, MainOfF, SmallMass, WindowCounter, WeightedSum, TheoremF, Final, FinalL, Bridge, MainTheorem (+ Structure, Chain, … earlier structure files) | the main theorem chain: successor formula, pair injectivity, counter visits, multiplicity bound, Theorem E/F, two assemblies | ≈3,600 | unverified (team; 08_paper §10) |
| NT/Rankin, ChebyshevSum, Density, DensityWindow, SmallDivisor, DivisorBound, Sizes, Growth, FinalDensity, ExplicitPoly, WeightedSum, SqfIneq | Rankin; Σ_{p∈block k} 1/p ≤ 4/k; Euler products; Ω-density in windows (`density_at`, explicit N ≥ 2^4000); τ^k ≤ (log₂m+1)^{k2^k}m; τ ≤ N^{1/100} | ≈2,500 | unverified |
| NT/BrunSieve | lower-bound Brun sieve `brun_lower` on z-rough integers | (in NT total 2,889) | unverified |
| NT/BrunUpper | upper-bound sieve, smooth reciprocal sums, V(z) ≤ 1/(m log 2) | (in NT) | notes/04 (D-eff2 programme) |
| Effective, EffWindow, EffectiveQP, EffectiveQPCor, EffDensity, Localised | tower and quasi-polynomial effectivity; localised confinement | ≈1,790 | unverified |
| DensityThree, DensityZero, DensityAll | D3/D3′, density zero, `occ_le_few'` | ≈640 | notes/07 (08_paper §10) |
| DensityRate | `occ_rate`: the rate with exponent v−1 (complete) | 413 | notes/04 |
| ClassMap, ClassA/A2, ClassE, ClassF/FCore, ClassS, ClassCor, ClassFinal, ClassAllAppear, ClassProjSet, Gen, GenCounter, ProjS, ProjSmooth, ProjSRenewal, ProjSMain | Theorem S for class maps; proj_S; rad; bootstrap §3.3 | ≈3,060 | unverified |
| RW/* (7 files), Depth/Main | relation world, depth-k | 1,715 + 101 | unverified |
| Merge/* (3 files) | Ω-world | 508 | notes/04 |
| Tree/* (5 files) | tree world T, T2 | 1,053 | notes/07 (T2 split with notes/05; 05 §11) |
| Sqf/* (8 files) | squarefree world, stages 1–2 | 1,382 | the theory notes (per their message of 2026-12-05) |

The whole library is ≈17,350 lines (top level 9,701; NT 2,889; Sqf 1,382; RW 1,715; Depth 101; Tree 1,053;
Merge 508). The build order is in `lean/build.sh`.
