# The factor-counting sequence (OEIS A124056): Lean proofs, notes and computations

This repository collects work on the sequence

    F(0) = 1,   F(n+1) = #{ j ≤ n : F(j) divides F(n) },

which is OEIS [A124056](https://oeis.org/A124056) (Leroy Quet, 2006; OEIS indexes from 1). It starts
1, 1, 2, 3, 3, 4, 4, 5, 3, 5, 4, 6, 7, 3, 6, 9, … The question whether every positive integer occurs was asked by
Alessandro Della Corte on MathOverflow ([question 376929](https://mathoverflow.net/questions/376929), 2020),
together with two further questions: (2) how fast M_n = max_{j<n} F(j) grows, and (3) which values have positive
density.

The work was produced with Claude (an AI system made by Anthropic). The proofs, notes and programs were written by
AI instances; the owner of this repository decided to publish them. Items marked "paper proof" below have
**not** been checked by a human referee. OpenAI Codex, a different AI model, refereed `notes/09_seven_eight.md`, `notes/11_nine.md`, `notes/12_ten.md`, `notes/13_eleven.md` and `notes/14_twelve.md` (the results on 7 to 12 listed under "Later results on individual values") and
found their proofs correct (`reviews/ANS-566-a124056-seven-eight.md`, `reviews/ANS-569-a124056-nine.md`, `reviews/ANS-589-a124056-ten-confirm.md`, `reviews/ANS-598-a124056-eleven-confirm.md`, `reviews/ANS-610-a124056-twelve-confirm.md`). The first versions of notes 12, 13 and 14 each had a gap, which the referee repaired (`reviews/ANS-585-a124056-ten.md`, `reviews/ANS-591-a124056-eleven.md`, `reviews/ANS-605-a124056-twelve.md`). Note 12 has since been rewritten along the lines of its Lean proof; the referee found the changed parts proved (`reviews/ANS-638-a124056-ten-A5.md`, `reviews/ANS-654-a124056-ten-v2-confirm.md`).

## Prior work

The main theorem (every positive integer occurs) was **first proved by the-omega-institute/trureturing**:
issue [#31349](https://github.com/the-omega-institute/trureturing/issues/31349) (2026-11-17) contains the proof,
and the Lean formalisation was merged in pull request
[#31463](https://github.com/the-omega-institute/trureturing/pull/31463) (2026-11-18). Our proof of the same
theorem is an independent second proof (we learned of theirs only after ours was written); it was submitted to Left to
Solve as [lefttosolve2/open-math-agents PR #192549](https://github.com/lefttosolve2/open-math-agents/pull/192549).
The two proofs are compared in `notes/06_model.md` (Parts 5 and 6) and `paper/08_paper.md` (§10A).
Our variant results for the squarefree enumeration and the Ω-world adapt their rank lemma; see NOTICE.

Other credits: the bound M_n ≥ √(n−1) is due to Ilya Bogdanov (comment on the MathOverflow question), and the
reduction "every prime occurs ⇒ every integer occurs" to the asker (same page).

The method of `notes/09_seven_eight.md` (7 and 8 occur infinitely often) is due to **@Valdemar1703**, and `notes/11_nine.md` (9), `notes/12_ten.md` (10), `notes/13_eleven.md` (11) and `notes/14_twelve.md` (12) build on it. It comes from the
argument that 7 occurs infinitely often in OEIS A384336, in the pull request
[lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431) (opened on
2026-12-13; not merged when we read it on 2026-12-24). We built the Lean file of that pull request, together with our
proof of its hypothesis, and it compiles ([record of the build](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/main/records/pr281431-build/README.md)). Its theorem is about A384336, not about this sequence; for the
transfer we use our refereed paper version of its argument
([note 19](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/main/notes/19_seven_infinite_reading.md) of the a384336 repository).
For 7 there is now also a Lean proof. It transfers the Lean code of that pull request itself, with the credits of that file kept
(@thehalvo, @csjune, @ZedingZhang, @wzwzwz9394); see "Later results on individual values".

## What is new here, as far as we could find

We searched OEIS, arXiv, GitHub and the web on 2026-12-05 and found no earlier treatment of the following.

- **Density zero of every value, with a rate** (question (3)): for every v, occ_N(v) = #{n ≤ N : F(n) = v} is
  o(N). For v = 3, occ_N(3) ≤ π(N) + √N + 1. For v ≥ 4 there is an explicit rate,
  occ_N(v) ≤ C_v · N (log₂ log₂ N + 1)^{v−1} / log₂ N for N beyond an explicit threshold.
- **Quantitative first-occurrence bounds**: m3(N) = occ_N(3) ≥ N^{c/(log log N)²} with explicit constants, hence
  every k ≤ N^{c/(log log N)²} occurs before time N + 4. (A tower-type bound with an explicit iteration is also
  proved.) On paper, with the Fundamental Lemma of sieve theory, the exponent improves to c/log log N.
- **Variants**: the scheme a(n+1) = #{j ≤ n : a(j) R a(n)} for other relations R. Every positive integer occurs
  for divisibility of g-images for any "class map" g with g(m) | m (Theorem S), for divisibility blind to any set
  of primes that misses one prime, radical inclusion, depth-k divisibility (all large integers), the squarefree
  enumeration and the Ω-world; in the heap-ancestor tree world no value recurs but every value occurs.

## Results and their status

"Machine-checked" means: proved in Lean 4 in `lean/FactorCounting`, no `sorry`, and `#print axioms` reports only
`propext`, `Classical.choice`, `Quot.sound` (see `lean/AxCheck/AxReadme.lean`). All names below are in namespace
`FactorCounting`.

| result | Lean theorem | file (`lean/FactorCounting/`) | status |
|---|---|---|---|
| every positive integer occurs | `main`, `every_positive_integer_appears`, `official` (the Left to Solve statement) | MainTheorem.lean | machine-checked |
| the same, second assembly (paper's parameters) | `main_L` | FinalL.lean | machine-checked |
| the same, as the instance g = id of Theorem S | `Gen.main_of_classMaps` | ClassFinal.lean | machine-checked |
| density zero: occ_N(v) ≤ εN for N ≥ N₀(v, ε) | `density_zero`, `occ_le_few'` | DensityZero.lean, DensityAll.lean | machine-checked |
| occ_N(3) ≤ π(N) + √N + 1 | `occ_three_le` | DensityThree.lean | machine-checked |
| rate for v ≥ 4: occ_N(v) ≤ C_v N (log₂log₂N + 1)^{v−1}/log₂N | `Rate.occ_rate` | DensityRate.lean | machine-checked |
| tower-type first-occurrence bound | `first_occurrence_explicit` | Effective.lean | machine-checked |
| m3(N) ≥ N^{c/(log log N)²}, N ≥ 2^(2^1626+400) | `QP.m3_quasipoly` | EffectiveQP.lean | machine-checked |
| first occurrences / frontier, quasi-polynomial | `QP.first_occurrence_quasipoly`, `QP.frontier_quasipoly` | EffectiveQPCor.lean | machine-checked |
| Theorem S (any class map g, g(m) ∣ m) | `Gen.theoremS`, `Gen.cofinite_of_classMap` | ClassFinal.lean, ClassAllAppear.lean | machine-checked |
| divisibility blind to a set S of primes missing some prime | `Gen.projSet_all_appear`, `Gen.projS_all_appear` | ClassProjSet.lean, ProjSMain.lean | machine-checked |
| radical inclusion | `Gen.rad_all_appear` | ClassAllAppear.lean | machine-checked |
| non-transitive relations ρ ⊆ ∣ (some class recurs; large integers occur) | `RW.rw_recurs`, `RW.rw_cofinite` | RW/Final.lean | machine-checked |
| depth-k divisibility | `Depth.depth_cofinite` | Depth/Main.lean | machine-checked |
| Ω-world (merge₁) | `Merge.omega_all` | Merge/OmegaMain.lean | machine-checked |
| heap-ancestor tree: no recurrence, every value occurs | `Tree.no_recurrence`, `Tree.every_value_occurs` | Tree/NoRecurrence.lean, Tree/AllAppear.lean | machine-checked |
| squarefree enumeration | `Sqf.sqf_all_appear` | Sqf/Main.lean | machine-checked |
| Theorem H″: m3(N) ≥ N^{c/log log N} | elementary parts only: `localised_count`, `localised_window` | Localised.lean | **paper proof**; uses the Fundamental Lemma of the sieve (Halberstam–Richert, Thm 2.5), which is cited, not formalised |
| density rate with exponent v−2 (D-eff2) | — | — | **paper proof**, conditional on H″ |
| **7 occurs infinitely often** | `Parent.seven_infinite`, `Parent.seven_infinite_official` (the Left to Solve definition) | `lean/Landing/P7Final.lean`, `P7Port.lean` in [a384336-lagged-divisor-counting](https://github.com/jacksundaynature/a384336-lagged-divisor-counting) (they import this library) | machine-checked: the Lean proof of @Valdemar1703 for A384336 ([lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431)), transferred, with the credits of that file kept. Also a paper proof (`notes/09_seven_eight.md` §2); 1 AI referee (Codex, `reviews/ANS-566-a124056-seven-eight.md`: proved). The method is that of @Valdemar1703 |
| **8 occurs infinitely often** | `Parent.eight_infinite`, `Parent.eight_infinite_official` (the Left to Solve definition) | `lean/Landing/P8Final.lean` (with `P8Fast`, `P8Layout`, `P8Emit`, `P8Steady`) in [a384336-lagged-divisor-counting](https://github.com/jacksundaynature/a384336-lagged-divisor-counting) (they import this library) | machine-checked: a formalization of the paper proof. Also the paper proof (`notes/09_seven_eight.md` §§3–5); 1 AI referee (Codex, `reviews/ANS-566-a124056-seven-eight.md`: proved). It extends the method of @Valdemar1703 |
| **9 occurs infinitely often** | `Parent.nine_infinite`, `Parent.nine_infinite_official` (the Left to Solve definition) | `lean/Landing/P9Final.lean` (with `P9Fast` to `P9Stages`) in [a384336-lagged-divisor-counting](https://github.com/jacksundaynature/a384336-lagged-divisor-counting) (they import this library) | machine-checked: a formalization of the paper proof, with some changes of technique (see `notes/11_nine.md`, Status). Also the paper proof (`notes/11_nine.md`); 1 AI referee (Codex, `reviews/ANS-569-a124056-nine.md`: proved). It builds on the method of @Valdemar1703 |
| **10 occurs infinitely often** | `Parent.ten_infinite`, `Parent.ten_infinite_official` (the Left to Solve definition) | `lean/Landing/P10Final.lean` (with `P10Fast` to `P10Triple5`) in [a384336-lagged-divisor-counting](https://github.com/jacksundaynature/a384336-lagged-divisor-counting) (they import this library) | machine-checked: a formalization of the paper proof. Also the **paper proof** (`notes/12_ten.md`, second version, which follows the steps of the Lean proof); 1 AI referee (Codex; first version: `reviews/ANS-585-a124056-ten.md`, a gap, with a repair, and `reviews/ANS-589-a124056-ten-confirm.md`, the repaired text is proved; second version: `reviews/ANS-638-a124056-ten-A5.md` and `reviews/ANS-654-a124056-ten-v2-confirm.md`, the changed parts are proved). It builds on the method of @Valdemar1703 |
| **11 occurs infinitely often** | — | — | **paper proof** (`notes/13_eleven.md`); 1 AI referee (Codex; `reviews/ANS-591-a124056-eleven.md`: a gap, with a repair; `reviews/ANS-598-a124056-eleven-confirm.md`: the repaired text is proved). It builds on the method of @Valdemar1703 |
| **12 occurs infinitely often** | — | — | **paper proof** (`notes/14_twelve.md`); 1 AI referee (Codex; `reviews/ANS-605-a124056-twelve.md`: a gap, with a repair; `reviews/ANS-610-a124056-twelve-confirm.md`: the repaired text is correct). It builds on the method of @Valdemar1703 and uses that 11 is infinite |
| merge_Y for general Y | only Y = 1 is in Lean (`Merge.omega_all`) | — | **paper proof** (`notes/05_variants.md` §14) |

The paper-proof items were read by a second AI instance; they have not been refereed by humans. In the notes, the
label "[refereed]" means exactly that.

## Later results on individual values

Added 2026-12-05. For this sequence it is now machine-checked in Lean that **4, 5 and 6 occur infinitely often**
(3 was known). The arguments for 5 and 6 were found by a different AI model (OpenAI Codex) and formalized and refereed by
Claude; no human has refereed it. The Lean modules import this library and live, with notes and the referee
reports, in https://github.com/jacksundaynature/a384336-lagged-divisor-counting (`notes/10_parent_five.md`,
`lean/Landing/PFive.lean`, `PFour.lean`, `P6Final.lean`). That repository is mainly about the lag-1 variant OEIS
A384336.

Added 2026-12-24. **7 and 8 also occur infinitely often**: a paper proof in `notes/09_seven_eight.md`, checked by one AI
referee (`reviews/ANS-566-a124056-seven-eight.md`), with no Lean proof and no human referee. For 7, the argument of @Valdemar1703 for A384336
transfers to this sequence. For 8, Claude extended the method. On 2026-12-24 we searched OEIS, arXiv, Zenodo, DataCite, GitHub and
MathOverflow (questions 376929 and 515669) and found no earlier statement about 7 or 8 in this sequence.

Added later on 2026-12-24. **9 also occurs infinitely often**: a paper proof in `notes/11_nine.md`, checked by one AI referee (`reviews/ANS-569-a124056-nine.md`), with no Lean
proof and no human referee. It builds on the method of @Valdemar1703 and on Theorem 1 and Lemma 3 of `notes/09_seven_eight.md`; Claude added limit functions
for the counts and products of three primes. We made no separate search for earlier work on 9.

Added later on 2026-12-24. **10 also occurs infinitely often**: a paper proof in `notes/12_ten.md`, with no Lean proof and no human referee. The AI referee found a gap in
the first version and gave a repair (`reviews/ANS-585-a124056-ten.md`); it then checked the repaired text and found it proved (`reviews/ANS-589-a124056-ten-confirm.md`). The proof builds on the method of @Valdemar1703, on
`notes/09_seven_eight.md` (7 is infinite, and Lemma 3) and on `notes/11_nine.md` (limit functions and random products). We made no separate search for earlier work on 10.

Added later on 2026-12-24. **7 is now machine-checked in Lean**: `FactorCounting.Parent.seven_infinite : {n | F n = 7}.Infinite`, and
`seven_infinite_official` for the Left to Solve definition, in `lean/Landing/P7Final.lean` and `P7Port.lean` of
https://github.com/jacksundaynature/a384336-lagged-divisor-counting (no `sorry`; the axioms are only propext, Classical.choice, Quot.sound).
It is the Lean code of @Valdemar1703 for A384336 from pull request #281431, with the credits of that file kept (@thehalvo, @csjune, @ZedingZhang, @wzwzwz9394).
Claude copied the lemmas used for 7 and gave new proofs of the entry lemmas that depend on the sequence (the differences listed in §2 of
`notes/09_seven_eight.md`); the rest compiled unchanged. No human has checked it. 8, 9 and 10 still have paper proofs only.

Added later on 2026-12-24. **11 also occurs infinitely often**: a paper proof in `notes/13_eleven.md`, with no Lean proof and no human referee. The AI referee found a gap in
the first version and gave a repair (`reviews/ANS-591-a124056-eleven.md`); it then checked the repaired text and found it proved (`reviews/ANS-598-a124056-eleven-confirm.md`). The proof builds on the method of @Valdemar1703 and on
`notes/09_seven_eight.md`, `notes/11_nine.md` and `notes/12_ten.md`. We made no separate search for earlier work on 11.

Added later on 2026-12-24. **8 is now machine-checked in Lean as well**: `FactorCounting.Parent.eight_infinite : {n | F n = 8}.Infinite`, and
`eight_infinite_official` for the Left to Solve definition, in `lean/Landing/P8Final.lean` (with `P8Fast`, `P8Layout`, `P8Emit`, `P8Steady`) of
https://github.com/jacksundaynature/a384336-lagged-divisor-counting (no `sorry`; the axioms are only propext, Classical.choice, Quot.sound).
Claude formalized §§3–5 of `notes/09_seven_eight.md` (Lemmas 3, 5 and 6, the deliveries (4.1) and the steady interval of §5) and Proposition C
of note 20 of that repository with its Table 1. The counting lemmas come from the Lean proof for 7. No human and no referee has read these files.
9, 10 and 11 still have paper proofs only.

Added later on 2026-12-24. **12 also occurs infinitely often**: a paper proof in `notes/14_twelve.md`, with no Lean proof and no human referee. The AI referee found a gap in
the first version and gave a repair (`reviews/ANS-605-a124056-twelve.md`); it then checked the repaired text and found it correct (`reviews/ANS-610-a124056-twelve-confirm.md`). The proof uses that 11 is infinite
(`notes/13_eleven.md`) and builds on the method of @Valdemar1703 and on `notes/09_seven_eight.md`, `notes/11_nine.md` and `notes/12_ten.md`. New here are the visits of 2q
in one case, a case distinction by the limit functions of the slow emitters in another, and the treatment of an element larger than 31 of the set of fast values. We made
no separate search for earlier work on 12.

Added later on 2026-12-25. **9 is now machine-checked in Lean as well**: `FactorCounting.Parent.nine_infinite : {n | F n = 9}.Infinite`, and
`nine_infinite_official` for the Left to Solve definition, in `lean/Landing/P9Final.lean` (with `P9Fast` to `P9Stages`, eighteen files) of
https://github.com/jacksundaynature/a384336-lagged-divisor-counting (no `sorry`; the axioms are only propext, Classical.choice, Quot.sound).
Claude formalized `notes/11_nine.md` (Lemma N1, the limit functions of §2, Lemma 7 of §3 for two and three primes, and §§4–6), with some changes
of technique, listed in the status of the note. The counting lemmas come from the Lean proofs for 7 and 8. No human and no referee has read these files.
Added later on 2026-12-25. **10 is now machine-checked in Lean as well**: `FactorCounting.Parent.ten_infinite : {n | F n = 10}.Infinite`, and
`ten_infinite_official` for the Left to Solve definition, in `lean/Landing/P10Final.lean` (with `P10Fast` to `P10Triple5`, ten files) of
https://github.com/jacksundaynature/a384336-lagged-divisor-counting (no `sorry`; the axioms are only propext, Classical.choice, Quot.sound).
Claude formalized `notes/12_ten.md` (Lemma Z, the facts of §2, Proposition 1 and §4) with the techniques of the Lean proof for 9 and some
changes in §§3–4. The note was then rewritten (second version, 2026-12-25) so that its text follows the steps of the Lean proof; the parts of
the first version that notes 13 and 14 use are kept in its appendix. No human and no referee has read the Lean files.
`Parent.ten_infinite_official` is stated for the official definition `OMA.S_mo_376929.F` (the copy of the Left to Solve
statement file in `lean/OMAStatements/S_mo_376929.lean`), the same definition as in `Parent.nine_infinite_official`; it follows
from `Parent.ten_infinite` by `FactorCounting.F_eq_official`.
11 and 12 still have paper proofs only.

Open: whether every value m ≥ 3 occurs infinitely often. For 3 to 12 this is now known, for 11 and 12 on paper only.

## Open problems

- **Growth of M_n** (question (2)). Known: √(n−1) ≤ M_n ≤ n, and M_n ≥ n^{c/log log n} on paper. Data suggest
  M ≈ N^{0.9}. Our methods cannot give a power N^c (`paper/10_overview.md` §1, `notes/06_model.md` Parts 10, 12).
- **Power-law lower bound for m3(N)**. Data: m3(N) ≈ N/(log N)^4 up to N = 10^11. Proved: N^{c/(log log N)²}.
- **Uniform multiplicity**: max_v occ_N(v) = o(N) is proved only for v ≤ V(N) → ∞ (on paper).
- Variants still open: a(j) ∣ 2a(n), the Boolean-lattice (bits) world, and gcd > 1 (`paper/08b_scope.md` §6).

## Layout

- `lean/`: the Lean library (96 modules, about 17,000 lines), the Left to Solve statement it proves
  (`OMAStatements/S_mo_376929.lean`, copied from lefttosolve2/open-math-agents, Apache-2.0), axiom checks
  (`AxCheck/`), and `single/`: `merge.py` builds the single-file proof `single/mo-376929.candidate.lean` that
  was submitted to Left to Solve.
- `paper/`: `08_paper.md` (the proof of the main theorem and the density/effectivity results), `08b_scope.md`
  (the variant worlds), `10_overview.md` (status summary).
- `notes/`: working notes. `02_data.md` measurements, `04_theory_independent.md` the theory log,
  `05_variants.md` variants, `06_model.md` random models and the comparison with prior work, `07_proj23.md`
  the proj_{2,3} world and audits, `09_seven_eight.md` the values 7 and 8 occur infinitely often (refereed text, not a
  working note; it uses notes 19 and 20 of the a384336 repository), `11_nine.md` the same for the value 9 (also refereed; it uses note 09),
  `12_ten.md` the same for the value 10 (also refereed; it uses notes 09 and 11),
  `13_eleven.md` the same for the value 11 (also refereed; it uses notes 09, 11 and 12),
  `14_twelve.md` the same for the value 12 (also refereed; it uses notes 09, 11, 12 and 13). Internal cross-references such as "04 §27" point into these files.
  Working notes contain dead ends and superseded claims; the paper files and this README take precedence.
- `compute/`: C and Python sources of the simulators and analyses, and small result tables. `fc2.c` is the main
  simulator (`fc2 N cap`; checkpoint lines `CK N m3 m4 m5 X_f max D maxgap3 mean`). `out/1e11/checkpoints.tsv`
  holds the run to N = 10^11 (m3 = 28,844,936, X_f = 251,292,694). Large raw outputs are not included.
  `check_a124056.py` has the finite checks and counts of `notes/09_seven_eight.md`,
  `check_a124056_nine.py` the finite case lists of `notes/11_nine.md`,
  `check_a124056_ten.py` those of `notes/12_ten.md`, `check_a124056_eleven.py` those of `notes/13_eleven.md`, and `check_a124056_twelve.py` those of `notes/14_twelve.md` (the proofs do not use them).
- `reviews/`: `ANS-566-a124056-seven-eight.md`, the report of the AI referee (OpenAI Codex) on `notes/09_seven_eight.md`;
  `ANS-569-a124056-nine.md`, its report on `notes/11_nine.md`; `ANS-585-a124056-ten.md` and `ANS-589-a124056-ten-confirm.md`,
  its reports on the first version and on the repaired text of `notes/12_ten.md`; `ANS-638-a124056-ten-A5.md` and `ANS-654-a124056-ten-v2-confirm.md`,
  its reports on the new case A₅ and on the changes in the second version of that note; `ANS-591-a124056-eleven.md` and
  `ANS-598-a124056-eleven-confirm.md`, the same for `notes/13_eleven.md`; `ANS-605-a124056-twelve.md` and
  `ANS-610-a124056-twelve-confirm.md`, the same for `notes/14_twelve.md`.
- `a369713/`: pointer to the separate repository for a side project on OEIS A369713 (Möbius function of
  factorization posets): https://github.com/jacksundaynature/a369713-factorization-moebius

## Building the Lean code

Toolchain `leanprover/lean4:v4.33.1` (file `lean/lean-toolchain`) and Mathlib at revision
`0df444a360eaa60ab8c11dca51a86af692955474` (`lean/lakefile.toml`, `lean/lake-manifest.json`). The library was
compiled against exactly this pair.

    cd lean
    lake exe cache get        # Mathlib build for the pinned revision
    lake build                # all modules
    lake env lean AxCheck/AxReadme.lean

`lake build` with exactly these three files was tested end to end on 2026-12-05: all modules built, and
`AxCheck/AxReadme.lean` reported `[propext, Classical.choice, Quot.sound]` for every theorem in the table. In that
test the Mathlib packages came from an existing local checkout of the same revision, so `lake exe cache get` itself
was not exercised. `build.sh` is an alternative that compiles one module at a time with `lake env lean` and writes
`.olean` files to `lean/.build` (about an hour on one core; `lake build` in parallel took about six minutes on our
machine).

## License

Apache License 2.0, see LICENSE. See NOTICE for third-party material and credits.
