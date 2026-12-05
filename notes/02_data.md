> Public-export note: these are working notes written by AI instances. "Refereed" in them means checked by
> a second AI instance, not by a human referee. The top-level README gives the current status of each result.

# 02 — Experimental data and empirical laws (cumulative)

Conventions. F(0)=1, F(n+1)=#{j<=n : F(j) | F(n)}. OEIS A124056 has offset 1: a(n)=F(n-1).
m_N(v) = #{n<=N : F(n)=v}; M(N) = m_N(3). "first missing" fm(N) = least positive integer not among F(0..N).
Every statement below is tagged **[measured ≤ N]** (checked exhaustively on the computed range) or
**[conjectural]** (extrapolation / heuristic) or **[proof]** (short argument given here; to be checked by the theorist).

## 0. Tools and reach

| file | what |
|---|---|
| `compute/fc.c` | exact simulator (spf sieve + occ[] divisor sums). `fc N [out.bin or -] [cap]`; optional value cap keeps memory at 8·cap bytes; prints checkpoints `CK N fm max M maxgap3 mean` to stderr. |
| `compute/an.c` | sequential pass over a stored run: checkpoints, decades, dyadic windows, 3-gap records, multiplicities, successor monotonicity, freeze runs. |
| `compute/an3.c` | second pass: primes by decade, 3-gap distribution, m(v)/m(3), prime multiplicity distribution, sources of small values, cascade, size of new primes. |
| `compute/dom.c` | tests "3 is the most frequent value" and the doubling statement D3. |
| `compute/an2.py` | numpy version of an3 (superseded: needs ~20 GB at N=1e9; usable at N ≤ 1e8). |
| `compute/out/1e8`, `out/1e9` | all TSV tables quoted below (1e8 and 1e9 prefixes). `out/1e10` streaming run to 1e10 (checkpoints + m(v), v ≤ 1000), finished. |

Validation: identical to the OEIS b-file (10^4 terms) and byte-identical to the naive python simulator
(`sim.py` logic) for 2·10^5 terms. Speed: 10^8 terms 6 s, 10^9 terms 135 s (single core, memory-bound).
Values stay far below n (max F(0..10^9) = 25,078,676), so with a value cap 10^10 terms need ~3.2 GB.
Regenerate: `cd compute; clang -O3 -o fc fc.c; ./fc 1000000000 data/f1000000000.bin 60000000;
clang -O3 -o an an.c; ./an data/f1000000000.bin out/1e9` (same for an3, dom).

## 1. Growth (table `out/1e9/checkpoints.tsv`, `decades.tsv`, `alpha_fit` below) [measured ≤ 1e9]

| N | fm(N) | max | distinct values | M(N)=#3 = #distinct primes seen | π(max) | max 3-gap so far | mean F |
|---|---|---|---|---|---|---|---|
| 1e5 | 2,824 | 9,543 | 5,235 | 688 | 1,181 | 986 | 855 |
| 1e6 | 13,064 | 63,255 | 32,401 | 3,441 | 6,338 | 2,698 | 4,380 |
| 1e7 | 99,162 | 443,349 | 208,591 | 18,679 | 37,210 | 7,291 | 24,076 |
| 1e8 | 640,038 | 3,175,830 | 1,413,864 | 107,925 | 228,575 | 14,526 | 142,566 |
| 1e9 | 4,719,317 | 25,078,676 | 9,997,916 | 663,902 | 1,570,559 | 22,848 | 899,815 |
| 2e9 | 8,506,146 | 48,179,575 | – | 1,158,787 | – | 29,850 | 1,583,240 |
| 5e9 | 18,430,539 | 112,629,726 | – | 2,435,420 | – | 37,199 | 3,362,530 |
| 1e10 | 35,100,187 | 210,632,240 | – | 4,292,299 | – | 40,372 | 5,969,614 |

Local exponents d log / d log N over each decade (1e5→1e6, …, 1e8→1e9):
mean F 0.709, 0.740, 0.772, 0.800; max 0.821, 0.846, 0.855, 0.897; M(N) 0.699, 0.735, 0.762, 0.789.
The exponents are **increasing**, so a pure power law does not fit. N/M(N) = 291, 535, 927, 1506 at
1e6..1e9; successive ratios 1.84, 1.73, 1.63 match (log N)^k with k ≈ 4.0–4.1 at every decade.
**[conjectural]** M(N) ≍ N/(log N)^4 and mean F ≈ 1.3·M(N) (ratio mean/M = 1.27, 1.29, 1.32, 1.36 at 1e6..1e9).
Median per decade ≈ 0.58·mean (right-skewed). fm(N) ≈ 5.2·mean ≈ 7·M and fm/max ≈ 0.18–0.22 (slowly decreasing).

Decade table (frac of terms ≤ 10 / ≤ 100 / ≤ 1000):
[1e6,1e7) 0.0099 / 0.063 / 0.142; [1e7,1e8) 0.0058 / 0.038 / 0.116; [1e8,1e9) 0.0036 / 0.025 / 0.092.
Small values never die out in the range: the fraction of terms ≤ 10 decays only like ≈ N^{-0.2}, i.e. like M(N)/N.

**Tail minimum .** min F on every dyadic window [2^k, 2^{k+1}) is 3 for all 2 ≤ k ≤ 29
[measured ≤ 1e9] — trivially, because 3 keeps recurring (each new prime is followed by 3, §3). So the tail-minimum chain
of 01_leads never starts in the data: m_i stays 3. The meaningful quantity is the 3-gap (§3).

## 2. Multiplicity profile (tables `multiplicity.tsv`, `mult_ratio.tsv`, `mult_shape.tsv`)

**Law M1 (stationary profile) [measured ≤ 1e9, conjectural beyond].** For each fixed small v, m_N(v)/m_N(3) converges:

| v | 4 | 5 | 6 | 7 | 8 | 10 | 12 | 20 | 50 | 100 |
|---|---|---|---|---|---|---|---|---|---|---|
| m/m(3) @1e5 | .840 | .782 | .754 | .692 | .651 | .616 | .574 | .454 | .260 | .158 |
| @1e7 | .836 | .763 | .714 | .680 | .647 | .606 | .569 | .470 | .336 | .238 |
| @1e9 | .840 | .765 | .717 | .681 | .653 | .609 | .577 | .491 | .366 | .278 |

For v ≤ 12 the ratio is constant to ±1% over four decades; for larger v it creeps up (the profile extends to
larger v as N grows: m(v) falls below m(3)/10 at v = 125, 159, 266, 392, 554 for N = 1e5..1e9). So
m_N(v) ≈ c(v)·M(N) for v in a growing window, and all small values occur with frequency ∝ new-prime rate.

**Law M2 (3 is the most frequent value) [measured ≤ 1e9].** m_N(3) > m_N(v) for every v ∉ {1,3} and every
N ≥ 130 (violations only at N = 2, 124, 129: v = 2, 10, 8). From N = 1374 on the runner-up is always 4, with
m(3)/m(4) ≥ 1.075 for N ≥ 1000 and → 1.19. (`out/1e9/dominance.tsv`)

**Law M3 (small values are produced by primes).** [proof] For a prime q, the k-th occurrence of q is followed by
exactly k+2 (divisors 1,1,q). Hence m_N(k+2) ≥ #{q prime : m_N(q) ≥ k} (up to the one pending successor), and in
particular every integer in [3, M(N)+2] has appeared: fm(N) ≥ M(N)+3. [measured ≤ 1e9] This lower bound is nearly
sharp for small j: fraction of occurrences of j whose predecessor is prime:

| j | 3 | 4 | 5 | 6 | 8 | 10 | 20 | 50 | 100 |
|---|---|---|---|---|---|---|---|---|---|
| frac pred prime @1e9 | 1 | .984 | .969 | .958 | .942 | .931 | .897 | .843 | .805 |

(the rest are composites. The value 4 behaves like a prime: its only proper divisor > 1 is 2 and m(2)=1, so the k-th
occurrence of 4 is followed by exactly k+3 [proof]; it contributes one occurrence to each j ≤ m(4)+3, invisible in the table.) Distribution of prime multiplicities at 1e9 (`prime_mult_dist.tsv`): fraction of seen primes with
m(q) ≥ k is .826, .742, .647, .531, .426, .303, .221 for k = 2, 3, 5, 10, 20, 50, 100 (≈ k^{-0.38}; the same fractions at
1e8 within 0.02) — another stationary law.

**Consequence of M2 [proof sketch, for the theorist].** If m_N(3) ≥ m_N(v) − C for all v and N (or more weakly
max_v m_N(v) ≤ f(m_N(3)) for some function f), the conjecture follows: under NOT-H2 (all multiplicities finite) L2 of
an early internal note gives sup_v m(v) = ∞, while m(3) < ∞. So **"the largest multiplicity is controlled by the number of
primes seen"** is a sufficient deterministic statement, and it survives to 1e9 in the strongest form (C=0, N ≥ 130).

## 3. New primes, the value 3, and the cascade

**3 ⇔ new prime [measured ≤ 1e9; proof for one direction].** F(n+1)=3 iff F(n) is a first occurrence none of whose
proper divisors > 1 has occurred. In the data every such F(n) (all 663,902 of them) is a prime: no composite ever
produces 3, so M(N) = #3 = #distinct primes seen exactly (column `newmin_composite` = 0 at every checkpoint). (This is
automatic once fm(N) > sqrt(max F), which holds from very early on.)

**Cascade [proof + measured].** New prime p → 3 → k+2 (k = index of that 3; verified 663,866/663,866) → Σ_{d|k+2} m(d)
→ … After two steps there is no fixed pattern (`cascade_examples.tsv`): the third term depends on the factorisation of
k+2 and is typically of order mean F. So there is no long deterministic cascade; the renewal is only p, 3, k+2.

**Where new primes come from [measured ≤ 1e9].**
* Every new prime exceeds fm at its time (necessarily) and has median size ≈ 10·mean F ≈ 0.4·running max
  (`newprime_size.tsv`: median p/mean = 6.5, 7.7, 9.0, 10.2, 11.0 in windows starting at 1e5..5e8). The ratio drifts up.
* The predecessor of a new prime is never prime (forced: a prime's successors are ≤ m(q)+2 ≤ M+2 < fm) and has median size
  ≈ 1.3·mean: an ordinary composite with many divisors.
* Primality of terms looks random: fraction of prime terms per decade 0.119, 0.101, 0.087 vs E[1/log F] = 0.123, 0.104,
  0.089 (`primes_by_decade.tsv`). Discoveries (first occurrences) are prime at rate ≈ 1/log(size): on [1e8,1e9]
  555,977 new primes among 8,584,052 discoveries = 6.5%, vs 1/log(7·10^6) ≈ 6.4%.
* New primes per step: 3.06e-3, 1.69e-3, 9.9e-4, 6.2e-4 on decades 1e5..1e9.

**3-gaps are exponential [measured ≤ 1e9].** In windows [a,2a), a = 1e6, 1e7, 1e8, 5e8 (`gap3_stats.tsv`): coefficient of
variation 1.016, 0.996, 0.997, 1.000; median/mean 0.694, 0.699, 0.694, 0.692 (exp: 0.693); q90/mean 2.26–2.30 (2.303);
q99/mean 4.43–4.73 (4.605); q999/mean 6.89–7.04 (6.908). Max gap/mean ≈ 11–13 ≈ log(#gaps). So the occurrences of 3
behave like a Poisson process with slowly varying intensity λ(N) = M'(N). Record gaps (`gap3_records.tsv`): 2,698 at 3.3e5,
7,291 at 9.2e6, 14,526 at 8.9e7, 22,848 at 7.8e8 — consistent with (N/M)·log M, not with any fixed power: a bound
gap ≤ N^{1/2} fails below 1e8 and holds after; gap ≤ N^{0.31} roughly tracks the records. **[conjectural]** max 3-gap up to N
≈ (N/M(N))·log M(N) ≈ (log N)^5.

## 4. Successor structure and freeze runs (`succ_increments.tsv`, `freeze_runs.tsv`)

* Successors of each value are strictly increasing: 0 violations in 10^9 steps; and the k-th occurrence of v>1 is followed by
  a value ≥ k+2: 0 violations (both are theorems; this is a consistency check of the code).
* For prime v the increments are always exactly 1 (88.2M increments); **v = 4 also** (its only proper divisor > 1 is 2, and
  m(2)=1 forever), so 4 behaves like a prime. For composite v ≠ 4: only 3.7% of increments are 1; increments ≥ 2 have a
  slowly decaying distribution (2: 16.0M, 10: 4.45M, 100: …).
* Maximal composite freeze runs (consecutive +1 increments, v ≠ 4): run-length counts 1: 8.5e8, 2: 1.1e7, 5: 5.5e5, 10: 7.2e4,
  20: 1.1e4, 50: 368, max 78 (at 1e9; max 42 at 1e8). All of the 2,000 longest runs are at v = 2q with q prime (2 is dead, so
  2q is frozen until q recurs); they sit at v ≈ 0.5·mean with successors ≈ 1,200 ≪ fm. So frozen runs are short, live far
  below the frontier, and cannot be the mechanism that creates new primes. **[measured ≤ 1e9]** Lead 1/4 ("long runs force a
  prime gap") gets no support: the longest runs (78) are tiny compared with their starting point (~1,200), whose integers
  have all been seen long ago.

## 5. Heuristic model

Measured ingredients: (i) value sizes scale with M (mean ≈ 1.3M, fm ≈ 7M, max ≈ 38M); (ii) the term is prime with
probability ≈ E[1/log F]; (iii) a term is a discovery (first occurrence) with probability ρ(N) ≈ 0.0196, 0.0134, 0.0095 on
decades 1e6..1e9 (ratio ≈ 0.7 per decade); (iv) discoveries happen in the frontier [fm, max] where values ≈ 10·mean, and are
prime with probability 1/log(size).
Model: M'(N) ≈ ρ(N)/log(c·M). With ρ(N) ≍ (log N)^{-3} this gives M ≍ N/(log N)^4, matching §1. ρ itself is the
probability that F(n+1) = Σ_{d|F(n)} m(d) lands outside the already-seen set; the seen set has density ≈ 1 below fm and
≈ 0.4 overall up to max. A full self-consistent model would need to explain why ρ decays (more of the [fm, max] window is
filled as N grows). **[conjectural]** Under this model Σ λ = ∞ with λ(N) ≈ (log N)^{-4}, so infinitely many new primes,
and the time of the K-th new prime is ≈ K (log K)^4.

What a proof would need (candidate deterministic statements; status at 1e9):
* **D-dom**: m_N(v) ≤ m_N(3) for all v ≠ 1 and N ≥ 130. SURVIVES (margin ≥ 7.5% for N ≥ 1000). Sufficient (with L2).
* **D-dom'**: m_N(v) ≤ C·m_N(3)+C' (weaker). Sufficient. SURVIVES.
* **D-window**: every dyadic window [N,2N) contains a 3 (a new prime) for N ≥ 4. SURVIVES (gaps ≤ 22,848 ≪ N); sufficient but
  as hard as the problem.
* **D3**: between consecutive 3s the running max at most doubles. SURVIVES (largest factor 1.387, at n=135); not sufficient alone.
* **D-fm**: fm(N) ≥ M(N)+3. PROVED (§2, M3). Shows fm → ∞ ⇔ M → ∞ (one direction trivial).
* **D-gap**: 3-gap at time N ≤ N^{1/2}: FAILS (7,291 > 3,038 = sqrt(9.23e6) at N = 9,228,072); ≤ N^{0.4}: fails (2,698 at N = 328,037 > 161).
* **D-run**: long composite freeze runs exist: FAILS as a mechanism (max 78, at small values).

## 6. Open measurement items (next)
* (done, §9) 10^10 streaming run.
* Discovery process: for discoveries x, the distribution of x/M and of the predecessor's divisor structure; the seen-density
  profile s(y) = fraction of [y, 1.1y] already seen, as a function of y/M (is it stationary?).
* Composite sources of small j (the 1.6–20% non-prime predecessors): what are they (p^2, 2q, ...)? Needed for a bound
  m(j) ≤ #primes + (controlled error), i.e. for D-dom.

## 7. Composite sources of small values; the frontier (`out/1e9/composite_sources.tsv`, `seen_profile.tsv`, `discovery_size.tsv`) [measured ≤ 1e9]

**Producers of small values are atoms, 4 and 2q.** Among all 3,468,397 occurrences of j ≤ 100 whose predecessor w is composite
and ≠ 4, **99.97% have w = 2q with q prime** (89.9% with q and 2q both previously seen; 9.8% first occurrence of 2q with q seen);
the remaining ~1,200 are pq (odd), p², and Ω ≥ 3 values. For j ≤ 6 the composite producers are exclusively 2q.
[proof] Since m(2) = 1, the k-th occurrence of 2q is followed by 3 + occ(q) + k (occ(q) at that time). So, up to an error of
≈ 3·10^-4 of the composite part, small values are produced by three "atom families": primes q (k ↦ k+2), the value 4
(k ↦ k+3), and the values 2q (k ↦ k+3+occ(q)). Each producer w yields each j at most once (strictly increasing successors), so
  m_N(j) ≤ #{primes seen} + #{2q seen} + 1 + E_N(j) ≤ 2·M(N) + 1 + E_N(j),
where E_N(j) = #{other composite w that produced j} (measured: E_N(100) = 28 at N=1e9, E_N(j) = 0 for j ≤ 6).
This is the decomposition a proof of D-dom' (m(v) ≤ C·M + C') would have to control: values v ≥ fm are produced by
"ordinary" composites, but a value can only be produced many times by many distinct producers each of whose proper divisors
> 1 is rare. NB: this bound is only for successors j; a value v with huge multiplicity must have m(v) distinct producers.

**The frontier in units of M.** Fraction of integers y seen by time N, as a function of y/M(N):

(bins of width 0.5·M; first bin where the seen fraction drops below the threshold)

| N | < 99.9% from y/M = | < 50% from | < 10% from | < 1% from |
|---|---|---|---|---|
| 1e7 | 6.0 | 10.5 | 15.0 | 19.0 |
| 1e8 | 7.0 | 12.5 | 17.5 | 23.0 |
| 1e9 | 8.5 | 14.5 | 20.0 | 26.5 |

The half-point moves by ≈ +2 per decade, i.e. ≈ 0.68·(log N)·M [conjectural law; three points]. Discoveries x at time N have
x/M concentrated around the half-point (window [1e8,2e8): mode 12–13, range 6.5–25) and are prime with probability
0.069–0.070 = 1/log(x) for x ≈ 1.4·10^6, uniformly across bins (`discovery_size.tsv`, column frac_prime_in_bin): no bias
for or against primes in any size bin.

## 8. Round 2 (follow-up requests R1–R7) [measured ≤ 1e9 unless stated; 1e10 values in §9]

Tools: `compute/land.c` (streaming simulator + landing statistics; `land N cap outdir`; output `out/land/`),
`compute/landsum.py` (summary of landing histograms), `compute/cross.c` (crossing events), `compute/req.c` (R1–R5,
sources by decade; output `out/1e9/`). X_f(n) = first missing value after F(0..n).

### 8.1 Landing distribution ρ_n = F(n+1)/X_f(n) (`out/land/landing_summary.tsv`, `landing_tail.tsv`)
Per decade of n; "disc" = F(n+1) is a first occurrence (then ρ ≥ 1 necessarily), "rev" = revisit.

| decade | class | count | q10 | median | q90 | q99 | P(ρ≥1) | P(ρ≥1.5) | P(ρ≥2) | P(ρ≥3) | P(ρ≥4) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1e5 | disc | 27,166 | 1.53 | 2.18 | 3.03 | 3.83 | 1 | .915 | .609 | .105 | .0052 |
| 1e6 | disc | 176,190 | 1.53 | 2.13 | 2.93 | 3.73 | 1 | .923 | .584 | .086 | .0028 |
| 1e7 | disc | 1,205,273 | 1.63 | 2.13 | 2.98 | 3.83 | 1 | .945 | .611 | .100 | .0058 |
| 1e8 | disc | 8,584,052 | 1.63 | 2.18 | 3.03 | 3.93 | 1 | .957 | .623 | .104 | .0085 |
| 1e5 | rev | 872,834 | .03 | .33 | 1.08 | 1.93 | .122 | .036 | .0077 | 1.7e-4 | 2e-6 |
| 1e6 | rev | 8.8e6 | .03 | .28 | .98 | 1.78 | .092 | .023 | .0041 | 5.9e-5 | 0 |
| 1e7 | rev | 8.9e7 | .03 | .28 | .88 | 1.68 | .076 | .019 | .0032 | 4.8e-5 | 1.7e-7 |
| 1e8 | rev | 8.9e8 | .03 | .23 | .83 | 1.63 | .062 | .015 | .0024 | 3.4e-5 | 1.9e-7 |

* **Discoveries: stationary** [measured 1e5..1e9]: median ρ ≈ 2.15, P(ρ ≥ 2) ≈ 0.61 ± 0.02, P(ρ ≥ 3) ≈ 0.10. So ~62% of
  first occurrences land at ≥ 2 X_f and ~38% in [X_f, 2X_f) (counts at N=1e9: 3,792,280 in [1,2), 6,205,635 ≥ 2).
  The tail is **faster than exponential**: P(ρ≥x) = .623, .104, .0085, 1.3e-4 at x = 2,3,4,5 (log-decrements 1.8, 2.5, 4.2
  per unit) — Gaussian-like with a hard edge at max/X_f ≈ 5.3. The very slow drift (P(≥4) .003 → .009) follows max/X_f.
* **Revisits**: P(ρ ≥ 1) decreases (12% → 6%) — revisits concentrate below X_f; tail also super-exponential
  (log-decrements 3.3, 4.3, 5.2 per unit above 1).
* R7: among first occurrences with ρ ≥ 2, the share of 2u-type (w ≡ 2 mod 4) is 0.25 at every N ≥ 1e5
  (1,551,946 / 6,205,635 at 1e9) = the share of integers ≡ 2 (mod 4): discoveries show **no arithmetic bias**.

### 8.2 S(N) = Σ_{j≤N} 1/F(j) versus X_f and M (`out/land/checkpoints.tsv`, 20 checkpoints per decade)

| N | S | X_f | M = m(3) | S/X_f | S/M | X_f/M | share of S from v≤10 / ≤100 / ≤1e3 |
|---|---|---|---|---|---|---|---|
| 1e5 | 1,503 | 2,824 | 688 | .532 | 2.18 | 4.10 | .52/.89/.99 |
| 1e6 | 7,731 | 13,064 | 3,441 | .592 | 2.25 | 3.80 | .51/.90/.97 |
| 1e7 | 42,873 | 99,162 | 18,679 | .432 | 2.30 | 5.31 | .49/.89/.98 |
| 1e8 | 257,278 | 640,038 | 107,925 | .402 | 2.38 | 5.93 | .47/.87/.99 |
| 1e9 | 1,641,408 | 4,719,317 | 663,902 | .348 | 2.47 | 7.11 | .46/.85/.99 |

* S/X_f keeps decreasing (non-monotone at small N: fm jumps); **worst value after N > 1000 is 0.870 at N = 1,387**
  (`# worst` line of checkpoints.tsv). So S ≤ X_f holds for all 1000 < N ≤ 1e9 with margin ≥ 13% and growing (≈ 2.9× at 1e9).
* S/M ≈ 2.2–2.5 is nearly constant (slow increase because the profile c(v) extends): **S ≈ M·Σ_v c(v)/v**; the mass of S is
  in small values (half from v ≤ 10, 99% from v ≤ 1000). So "S ≤ C·X_f" is equivalent in the data to "X_f ≥ c·M", and X_f/M
  grows (4 → 7). Unconditionally X_f ≥ M+3 (§2 M3), so S ≤ C·X_f would follow from S ≤ C·M, i.e. from a bound of the profile
  Σ_v m_N(v)/v ≤ C·m_N(3) — an averaged form of L-dom.

### 8.3 L-dom and S11 along time (same file)
* L-dom ratio m(3)/max_{v≠1,3} m(v) (runner-up always 4 after N=1374): 1.19 ± 0.01 at every checkpoint 1e5..1e9.
* S11 (04 §10.4): E11 = #first occurrences of 2u (u odd > 1, all prime factors of u unseen) vs U = #primes seen exactly once:
  (15, 126), (62, 592), (269, 3332), (1428, 18893), (8753, 115267) at 1e5..1e9. Ratio U/E11 = 8.4, 9.5, 12.4, 13.2, 13.2.

### 8.4 Crossing events (Lemma 2.5 of notes/03) (`out/1e8/crossing.tsv`, `out/1e9/crossing.tsv`)
Sampled x (class A: x = F(t), t uniform in [N/2,N]; class B: x uniform in [X_f(N), max]); counters D_s(x) tracked exactly;
event = D steps onto g with X_f(s) < g ≤ max F(0..s), g not yet a value. 0 violations of the lemma (succ < g whenever g is
never a value) in 7.2e6 (1e8, K=300) and 8.0e6 (1e9, K=100) events. Distribution of F(s+1)/g: median 0.12 (A, g never a value),
0.14 (A, g later a value), 0.16–0.18 (B); mean 0.16–0.24; essentially nothing above 0.7. Stable between 1e8 and 1e9.
The successor equals g (discovery of g) in only 1393/3.79e6 (1e8) and 331/6.65e6 (1e9) of the "later-value" events.
So a crossing typically produces a successor at ~1/7 of the crossed level, i.e. well below X_f in most cases.

### 8.5 R1 towers (`out/1e9/towers.tsv`)
m_N(2^a), a = 1..8 at 1e9: 1, 557389, 433601, 349960, 282961, 222519, 166992, 116832; ratios m(2^{a+1})/m(2^a) for a ≥ 2:
0.78, 0.81, 0.81, 0.79, 0.75, 0.70 (same ±0.02 at 1e8). m(3^a): 663902, 417946, 297975, 201162, 119644, 45554, 2052, 863;
ratios 0.63, 0.71, 0.68, 0.60, 0.38, 0.045 — a sharp cutoff at 3^7 = 2187 (in the valley, §8.7). m(5^a): 508140, 304799, 168838,
57032, 724, … (cutoff at 5^5 = 3125). m(2^a 3^b), a,b ≤ 3: rows a=0..3: [–, 663902, 417946, 297975], [1, 476183, 337453, 236758],
[557389, 382987, 272478, 179154], [433601, 308581, 211816, 127787]. M_N(v) = Σ_{d|v} m(d) is in the file.

### 8.6 R2/R3/R4
* **R2: the value distribution is bimodal** (`NW.tsv`). At 1e9: 9.5% of all terms are ≤ 1024, 10.6% ≤ 2048, only 0.5% in
  (2048, 8192], then the bulk around M (52% ≤ 524288). Local slope of N(W) in W: 0.85 at W=16..32 falling to 0.02 at W ≈ 2^11–2^13
  (the valley), then 0.5–0.57 near W ≈ M. At 1e8 the valley is at W ≈ 2^11 (12.1% ≤ 1024, 12.6% ≤ 2048). The small population
  is the image of the "atom families" (primes, 4, 2q: k ↦ k+2, k+3, …), whose multiplicities are mostly < 1000 (§2); the bulk is
  the image of ordinary composites (successor ≈ M·Σ_{d|x} c(d)).
* **R3: value density** (`density.tsv`): V_N(X) = 1 up to X ≈ X_f; on dyadic ranges beyond it the density drops sharply
  (1e8: 0.98 on [2^19, 2^20), 0.35 on [2^20,2^21), 0.009 on [2^21, max]); even and odd X have identical densities to 3 decimals.
* **R4: Ω** (`omega.tsv`) on [N/2, N]: mean Ω = 3.12, 3.30, 3.46, 3.60 at 1e6..1e9 (≈ log log F + 0.6); max Ω 15, 17, 20, 23;
  share Ω ≤ 2: 0.41, 0.36, 0.33, 0.30; share τ ≤ 8: 0.70, 0.65, 0.60, 0.57; mean ω 2.36 … 2.83. Ω grows like a normal-order
  log log, as for random integers of the same size.
* **R5 tower runs** (`tower_runs.tsv`): for v = 3^a the share of +1 increments falls with a (9: 39%, 27: 22%, 81: 13%, 243: 7%,
  729: 3%); max run 14, 10, 6, 5, 3. Over the gaps > 1 the in-between proper-divisor occurrences are essentially *all*
  occurrences of the proper divisors (e.g. v=81: 3:663878 of 663902, 9:417925, 27:297968) — every occurrence of 3, 9, 27 falls
  in some gap of 81, as it must; the run structure carries no extra information beyond the multiplicities.

### 8.7 Composite sources of small j by decade (`sources_by_decade.tsv`)
For j = 4..30 the predecessor is a prime or 2q (plus exactly one 4 per j); p², pq odd and other types are 0 for all j ≤ 30 in every
decade up to 1e9. Share of 2q among predecessors: j=4: 1.6% (all decades); j=10: 9.9%, 7.9%, 6.6%, 6.9% (1e6, 1e7, 1e8, 1e9
decades); j=30: 16.3%, 14.7%, 12.5%. Stationary to within ~3 points.

## 9. The 10^10 runs (`out/1e10/`, `out/land/checkpoints.tsv`, `out/land/landing_summary.tsv`) [measured ≤ 1e10]
Both streaming runs (fc: 2263 s CPU; land.c) finished; their common quantities agree exactly.

| N | M=m(3) | X_f | max | mean F | max 3-gap | S | S/X_f | S/M | X_f/M | L-dom m(3)/m(4) | U/E11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1e9 | 663,902 | 4,719,317 | 25,078,676 | 899,815 | 22,848 | 1,641,408 | .348 | 2.47 | 7.11 | 1.191 | 13.2 |
| 2e9 | 1,158,787 | 8,506,146 | 48,179,575 | 1,583,240 | 29,850 | 2,891,282 (N=1.995e9) | .340 | 2.50 | 7.35 | 1.190 | 13.3 |
| 5e9 | 2,435,420 | 18,430,539 | 112,629,726 | 3,362,530 | 37,199 | 6,185,499 (N=5.01e9) | .336 | 2.53 | 7.55 | 1.189 | 13.4 |
| 1e10 | 4,292,299 | 35,100,187 | 210,632,240 | 5,969,614 | 40,372 | 10,985,956 | .313 | 2.56 | 8.18 | 1.189 | 13.5 |

* Local exponents over 1e9→1e10: M 0.811, mean 0.822, max 0.925, X_f 0.871 (previous decade 0.789, 0.800, 0.897, 0.868):
  still increasing. N/M = 2330 at 1e10; ratio to 1e9 is 1.547, vs 1.542 predicted by (log N)^4.1 — **the N/(log N)^4 law
  survives one more decade** [measured]; a constant power law would need the ratio to stay ≈ 1.6–1.7.
* Profile: m(4)/m(3) = 0.8414, m(5)/m(3) = 0.767, m(10)/m(3) = 0.612 at 1e10 (stationary, cf. §2).
* L-dom: runner-up is still 4, ratio 1.1885 (1.19 ± 0.01 at every checkpoint 1e5..1e10). S11: U/E11 = 735,201/54,448 = 13.5.
* S/X_f = 0.313 at 1e10, still decreasing; worst value after N > 1000 remains 0.870 at N = 1387 (whole range ≤ 1e10).
  Mass of S: 44% from v ≤ 10, 83% ≤ 100, 98.5% ≤ 1000.
* Landing law on the decade [1e9, 1e10): discoveries 63,227,514, median ρ 2.13, P(ρ≥2) = 0.615, P(ρ≥3) = 0.100,
  P(ρ≥4) = 0.0098 (stationary, cf. §8.1); revisits P(ρ≥1) = 0.051 (still drifting down), P(ρ≥2) = 0.0017.
* Discoveries ≥ 2X_f of type 2u: 11,280,303 / 45,116,146 = 0.250.

### 9.1 Revisits of primes (`compute/prv.c`; `out/1e9/prime_age.tsv`, `revisit_position.tsv`, `G_k.tsv`, `compensation.tsv`) [measured ≤ 1e9]
Context: m_N(4) = T_2 + E11_N (notes/04 §16.4), where T_k = #{primes seen ≥ k times} and T_1 = m3. So c(4) = 1 − U/m3 + E11/m3,
with U = T_1 − T_2 the number of primes seen exactly once.

**(0) Exact law: every prime below X_f has been revisited.** The number of primes q < X_f(N) with occ_N(q) = 1 is exactly 1 (the
dead prime 2) at N = 1e6, 1e7, 1e8, 1e9. At 1e3, 1e4, 1e5 there were 2 (the largest being 73, 379, 2777). So for N ≥ 1e6, U − 1 =
#{primes q ≥ X_f seen once}: all of the "not yet revisited" mass lives at or above the frontier.

**(c) G(k) = T_k/T_1** (`G_k.tsv`; k = 2, 3, 5, 10, 20):

| N | all | q < X_f | X_f ≤ q < 2X_f | q ≥ 2X_f | share of seen primes in the three zones |
|---|---|---|---|---|---|
| 1e6 | .828 .736 .624 .489 .366 | 1.000 .999 .998 .984 .809 | .873 .740 .478 .121 .0008 | .328 .094 .005 0 0 | .452 / .360 / .188 |
| 1e7 | .822 .731 .626 .501 .384 | 1.000 1.000 .998 .946 .752 | .770 .572 .308 .050 0 | .164 .024 .0005 0 0 | .510 / .382 / .108 |
| 1e8 | .825 .738 .639 .517 .412 | 1.000 1.000 1.000 .988 .853 | .821 .649 .404 .104 .0007 | .194 .036 .0007 0 0 | .483 / .386 / .131 |
| 1e9 | .826 .742 .647 .531 .426 | 1.000 1.000 1.000 .987 .855 | .793 .615 .381 .102 .0007 | .161 .025 .0005 0 0 | .497 / .392 / .110 |

The overall G(k) is stationary (G(2) = .826 ± .003) and creeps up slowly for k ≥ 10. The zone shares and the zone-wise G(2)
fluctuate by a few percent but compensate. Decomposition at 1e9: 1 − G(2) = .174 = .392·(1 − .793) + .110·(1 − .161) = .081 + .092.
So "why 0.174" is: about 39% of the seen primes sit in [X_f, 2X_f), and 21% of those are still unrevisited; about 11% sit above
2X_f, and 84% of those are unrevisited.

**(a) Revisits versus age.** r = occ_N(q) − 1; bins of width 0.25 in each age variable (full tables in the file).
* **Not Poisson.** var/mean = 1.9–2.1 in the youngest bin, rising to 10–25 at ages 1–3; P(r=0) is far above e^{−mean}
  (m3-age bin [0.25, 0.5) at 1e9: P0 = .178 vs e^{−3.53} = .029). The counts are a mixture over positions (see b): conditional on
  age, the spread comes from where q sits relative to the frontier.
* **Which age is stationary.** P(r=0) by bin [0, .25), [.25, .5), [.5, .75), [.75, 1) at 1e6, 1e7, 1e8, 1e9:
  - A3 = ln(m3(N)/m3(t_q)): .632/.636/.628/.623; .157/.187/.183/.178; .035/.038/.032/.036; .000/.003/.003/.004 — **stationary**.
  - A1 = ln(X_f(N)/X_f(t_q)): .506/.632/.663/.671; .056/.183/.192/.217; … — drifts.
  - A2 = ln(N/t_q): .743/.698/.691/.679; .342/.300/.286/.261; … — drifts down.
  Mean revisits in the A3 bins: 0.64–0.71, 3.0–3.5, 6.6–9.7, 14–22, 25–43 — the young bins are stationary, the old bins grow
  slowly with N (old primes are small, below X_f, and are fed by the growing bulk). **Use A3 (the number of primes seen since q):
  the probability that a prime is still unrevisited after m3 has grown by a factor e^a is a fixed function, ≈ .63, .18, .035,
  .003 for a in the bins above.**

**(b) Revisit intensity by position** x = q/X_f(n) at the revisit time; landings on already-seen primes; exposure = Σ over time
of #seen primes with q/X_f in the bin (sampled every 4096 steps). Atom predecessors (prime, 4, 2·prime) land only at x < 0.5, as
they must: they produce values ≤ M+3 < X_f/5. Bulk-composite intensity per prime per step, decade [1e8, 1e9) (decade [1e7, 1e8) in
brackets), at x = 0.5, 1.0, 1.5, 2.0, 2.5, 3.0: 1.89e-7 (1.60e-6), 5.09e-8 (4.68e-7), 1.73e-8 (1.46e-7), 5.74e-9 (5.01e-8), 2.08e-9
(2.08e-8), 7.3e-10 (7.7e-9).
* **The shape is stationary.** Relative to x = 0.5 it is 1, .27, .092, .030, .011, .0039 (1e8 decade) against 1, .29, .091, .031,
  .013, .0048 (1e7 decade): about exp(−2.2 x) per unit of x, i.e. a factor ≈ 3 per half-unit.
* The level falls by about 8.5 per decade, i.e. ∝ 1/N up to a slowly growing factor.
* In the bin x < 0.5, atom landings are 2/3 of all prime revisits (19.7M atom vs 10.1M bulk in the 1e8 decade).

**(d) The compensation N/X_f vs revisit mass above X_f** (per decade [lo, 10·lo); `compensation.tsv`):

| decade | N/X_f at end | frac of revisits with ρ ≥ 1 | revisits ρ≥1 per step | product (N/X_f)·frac | prime revisits above X_f per step | X_f growth per step | mean #seen primes ≥ X_f | rate per such prime per step | × N_end |
|---|---|---|---|---|---|---|---|---|---|
| 1e5 | 76.5 | .1220 | .1183 | 9.34 | .01278 | .0113 | 1,072 | 1.19e-5 | 11.9 |
| 1e6 | 100.8 | .0916 | .0898 | 9.23 | .00800 | .0096 | 5,631 | 1.42e-6 | 14.2 |
| 1e7 | 156.2 | .0757 | .0747 | 11.83 | .00574 | .0060 | 33,084 | 1.73e-7 | 17.3 |
| 1e8 | 211.9 | .0616 | .0611 | 13.06 | .00408 | .00453 | 203,650 | 2.00e-8 | 20.0 |

(X_f growth per step = (X_f(end) − X_f(start))/decade length.)
* The product (N/X_f)·(fraction of revisits above X_f) **increases** (9.3 → 13.1): the shrinking share of revisits above the
  frontier is more than compensated by the growth of N/X_f. The number of revisit landings above X_f per step stays ≈ 13·X_f/N.
* Prime revisits above X_f per step track the frontier speed dX_f/dN (ratio .80–.96 over the last three decades): roughly one
  prime revisit above the frontier for each unit the frontier moves.
* The per-prime revisit rate above X_f behaves like c/N with c = 12, 14, 17, 20 (≈ log N growth). A prime that stays above the
  frontier for a factor e^a in time collects ≈ c·a revisits; this is the mechanism behind the A3-stationary P0 law in (a).

## 10. Requests T1–T3 (`compute/t123.c`, tables `out/1e8/soft_barrier.tsv`, `barrier_density.tsv`, `hc_terms.tsv`) [measured ≤ 1e8]

**T1 soft-barrier mass.** Z_g = #{s ≤ N : F(s+1) < g}, HZ_g = Σ_{s ≤ N, F(s+1) < g} 1/F(s), H_N = Σ_{j ≤ N} 1/F(j) (= S(N)).

| N | g | Z_g | HZ_g | HZ_g/g | H_N/g | Z_g/g² |
|---|---|---|---|---|---|---|
| 1e6 | 10 / 100 / 1000 / 10^4 | 18,402 / 119,709 / 280,270 / 881,500 | 20.3 / 279 / 2,351 / 7,517 | 2.03 / 2.79 / 2.35 / 0.75 | 773 / 77.3 / 7.73 / 0.77 | 184 / 12.0 / .28 / .0088 |
| 1e7 | 10 / 100 / 1000 / 10^4 / 31623 | 98,335 / 681,908 / 1.56e6 / 4.19e6 / 7.49e6 | 21.6 / 302 / 2,701 / 22,028 / 38,611 | 2.16 / 3.02 / 2.70 / 2.20 / 1.22 | 4287 / 429 / 42.9 / 4.29 / 1.36 | 983 / 68 / 1.56 / .042 / .0075 |
| 1e8 | 10 / 100 / 1000 / 10^4 / 10^5 / 316228 | 569,894 / 4.11e6 / 1.20e7 / 1.68e7 / 5.70e7 / 8.77e7 | 22.7 / 320 / 3,029 / 26,417 / 188,418 / 249,067 | 2.27 / 3.20 / 3.03 / 2.64 / 1.88 / 0.79 | 25728 / 2573 / 257 / 25.7 / 2.57 / 0.81 | 5699 / 411 / 12.0 / .17 / .0057 / .00088 |

(half-decade grid in the file; levels up to fm(N) = 13,064 / 99,162 / 640,038.) HZ_g/g stays in [1.9, 3.3] for all g ≤ fm/6 and grows
only slowly with N at fixed g (g=100: 2.79, 3.02, 3.20); it falls below 1 only for g within a factor ≈ 2 of fm. Z_g/g² is NOT bounded
(at fixed g it grows ∝ M(N)): small successors are frequent. H_N/g at g ≈ fm is ≈ S/X_f (§8.2).

**T2 barrier density (N = 1e7, fm = 99,162).** D_{N/2}(x) = #{j ≤ N/2 : F(j) | x}.

| g | frac of x ∈ [g,4g] with D_{N/2}(x) ≥ g−1 | frac of terms F(n), n ∈ (N/2,N] | frac of distinct values in (N/2,N] | frac of terms ≥ g |
|---|---|---|---|---|
| fm/2 = 49,581 | 0.145 | 0.139 | 0.145 | 0.146 |
| fm = 99,162 | 0.028 | 0.026 | 0.029 | 0.028 |

Actual late terms land in the barrier set R_g at the **same rate as uniformly random integers** of that size. So the pinning of
Cor 2.6 (under NOT-H2 every late term would lie in R_g) is not even approximately present in the real sequence: only 2.6% of the
late terms at g = fm qualify.

**T3 terms with Ω(F(n)) ≥ c·ln F/ln ln F** (F ≥ 3; N = 1e8; fraction of each decade):

| c | 1e4 | 1e5 | 1e6 | 1e7 | gaps in [1e7,1e8]: mean / median / q99 / max |
|---|---|---|---|---|---|
| 0.5 | .818 | .780 | .699 | .704 | 1.42 / 1 / 4 / 14 |
| 0.75 | .524 | .505 | .433 | .443 | 2.26 / 2 / 8 / 28 |
| 1 | .317 | .299 | .247 | .236 | 4.23 / 3 / 17 / 61 |

Longest run of consecutive n with Ω < 0.75·ln F/ln ln F, per decade: 13, 14, 15, 26, 27 (decades 1e3..1e7; ends at n = 5,257;
23,855; 138,741; 7,286,561; 49,804,176). At these sizes (ln F/ln ln F ≈ 4.5–5) the threshold is mild, so these terms are common
and the gaps are short; the shares drift down slowly (c=1: 0.32 → 0.24), consistent with Ω(F) having normal order log log F
(§8.6), which grows more slowly than ln F/ln ln F. [conjectural] The share for every fixed c tends to 0, slowly.

## 11. Seed space (`compute/gen.c`, `compute/ladder.c`, seeds in `compute/seeds/`, results in `out/seeds/`)

**Rule.** Seed L = (L_0..L_{k-1}) of positive integers; a_i = L_i (i < k); for n ≥ k−1, a_{n+1} = #{j ≤ n : a_j | a_n} (count
includes j = n). [proof] The count is always ≥ 1 (a_n divides itself), so 0 never occurs and needs no convention. If the seed has
no 1, a count of 1 happens exactly at a first occurrence with no earlier divisor; after that 1 is an entry and every later count
is ≥ #1 + 1. Write ones = #1-entries (frozen once 1 is present, since counts are then ≥ 2) and r = ones + 1 — the **renewal
value**: the successor of a first occurrence with no earlier divisor > 1 (r = 3 for the true sequence). Values 2 ≤ v ≤ ones that
are not in the seed can never occur [proof: every later count is ≥ ones + 1].

**Exhaustive: all 22,620 seeds of length ≤ 4 with entries in 1..12, N = 1e6** [measured]:
* 1 always appears (ones ∈ {1: 4,246 seeds, 2: 18,328, 3: 45, 4: 1}; never 0).
* In **every** seed the most frequent value > 1 is r. Its multiplicity at 1e6 lies in a narrow band (3,241–3,617; true seed 3,441).
  Its growth factor from 1e5 to 1e6 is 4.62–5.34 (median 4.97; true seed 5.0).
* Every seed has 1,191–1,428 new primes in (N/2, N], a tail minimum on [N/2, N] equal to r, gcd 1 of the late terms, and no
  periodicity (period ≤ 500 tested on the last 2,000 terms).
* The first missing value grows (median 15,778 at 1e6) except in 353 seeds where it is stuck at a value ≤ ones. All 353 are
  explained by the blocked values 2..ones (e.g. (1,1,5): 2 never occurs).
* Late behaviour is **universal**: the seed changes nothing qualitatively and moves the constants by only a few percent.

**Structured seeds, N = 1e7** (`structured.tsv`, `extreme.tsv`): k copies of v (v ∈ {1..7, 12, 30, 97, 210}, k ≤ 100), 1..k
(k ≤ 200), even numbers, multiples of 6 and of 30, no 1 at all ((2), (3), (2,3), (6), primes ≤ 13, (4,6,8,9,10), (720720)),
large primes (999983; 1000003; 104729, 1299709), pairs (1,1,2,2,…), 720720 ×1000, 2 ×1000, 2..1000, primes ≤ 100 each ×10,
2^1..2^20, 1..100 each ×100. All of these show the same picture: m(r) ≈ 16,000–19,500 at 1e7 (growth ×5.1–5.4 per decade),
v* = r, ~7,500 new primes in the second half, tail min r, gcd 1, aperiodic. The seed 1..k gives ones = 1, r = 2 and a profile
shifted by one (2 plays the role of 3). Large-prime seeds merge into the true sequence immediately: (999983) and (1000003)
reproduce F exactly after the first term.

**The only qualitatively different regime: many 1s — a provable "odometer" transient.** For the seed 1^k (k ones):
* In the first part the values stay in {k} ∪ (k, 2k]. Every value x ∈ (k, 2k) has no proper divisor > 1 among the entries, so
  a_{n+1} = k + occ_n(a_n) exactly (0 violations for k = 10..3000).
* The sequence is a pure "how often have I seen this" counter on the window (k, 2k] (e.g. k = 10^4: 10000, 10001, 10001, 10002,
  10001, 10003, …, 10001, 20000, 10002, 10002, 10003, 10002, …): the renewal value r = k+1 alternates with an increasing ladder.
* **The first value > 2k appears at n = k² + k + 1 exactly** (k = 10, 30, 100, 300, 1000, 3000: n/k² = 1.110, 1.034, 1.010,
  1.003, 1.001, 1.000).
* After that the generic behaviour resumes. For k = 10^4: at 4e7, m(r) = 10^4 and max = 2·10^4 (still inside the transient);
  at 4e8, m(r) = 32,238, there are 2,908 new primes in (2e8, 4e8], and max = 127,274. For k = 1000 the sequence is generic by 1e7.
* So within this rule, a bounded, non-generic regime exists, but only as a transient of length ≈ k² created by a heavy prefix.
  It never persists, and it consists of exactly the mechanism that makes primes recur in the true sequence (prime q: k ↦ k+2).
  The window (k, 2k] has no internal divisibility, which is what makes the dynamics an exact counter. [conjectural] For every
  finite seed the analogue of the conjecture holds (r occurs infinitely often); no anomalous seed was found.

## 12. Who discovers the primes (`compute/disc.c`, `out/1e9/discoverers.tsv`) [measured ≤ 1e9]
For every step n → n+1, with predecessor x = F(n), M = m_n(3) and k = occ_n(x) (x's own occurrence index, counting this one).
Classes: NP = F(n+1) is a new prime; ND = F(n+1) is a new composite; BASE = every 64th step. The count F(n+1) = c_n(x) is split
into contributions from divisors d ≤ 100 (small), 100 < d < x (medium) and d = x (self).

| decade | class | count | med x/M (q10–q90) | med x/X_f | med τ(x) (q90) | mean Ω(x) | k=1 / k=2 / k>20 | med k | small / medium / self | x ≤ 1000 |
|---|---|---|---|---|---|---|---|---|---|---|
| 1e6 | NP | 15,238 | 1.76 (0.45–5.7) | .347 | 48 (72) | 7.3 | .022/.019/.767 | 66 | .870/.129/.001 | .033 |
| 1e6 | ND | 160,952 | 1.78 (0.45–5.7) | .350 | 48 (72) | 7.4 | .023/.019/.763 | 66 | .868/.131/.001 | .033 |
| 1e6 | BASE | 140,625 | 1.54 (0.02–5.4) | .301 | 8 (24) | 3.3 | .020/.016/.797 | 86 | .735/.116/.149 | .141 |
| 1e8 | NP | 555,977 | 1.74 (0.33–6.0) | .263 | 90 (144) | 8.6 | .010/.009/.885 | 191 | .771/.229/.000 | .012 |
| 1e8 | ND | 8,028,075 | 1.74 (0.33–6.0) | .263 | 96 (144) | 8.6 | .011/.009/.885 | 192 | .770/.230/.000 | .012 |
| 1e8 | BASE | 14,062,500 | 1.61 (0.005–5.8) | .236 | 8 (32) | 3.6 | .010/.008/.895 | 228 | .719/.174/.107 | .092 |

(all decades 1e3..1e8 in the file.)
* **The prime discoverers are exactly the discoverers in general.** Every statistic of the predecessor of a new prime agrees with
  that of the predecessor of a new composite to 2–3 digits, in every decade. Whether a discovery is prime is independent of who
  made it (consistent with §3: discoveries are prime with probability 1/log).
* **The discoverers form a recognisable class:** bulk values (x ≈ 1.7·M, median; far below X_f, about X_f/4) that are **highly
  divisible**: median τ = 90–96 against 8 for a typical term, Ω ≈ 8.6 against 3.6, and τ growing with N (12, 20, 32, 48, 64,
  90 by decade). They are old values with many previous occurrences (median k = 191, i.e. revisited, not first visits; k = 1 in
  only 1%). Their count is ~77% from small divisors d ≤ 100 and ~23% from medium divisors; their own occurrences contribute nothing.
  Mechanism: a discovery needs a count above X_f ≈ 8M, and with small-divisor multiplicities ≈ c(d)·M this requires
  Σ_{d|x, d≤100} c(d) ≳ 6–8, which only values with many small divisors reach (κ(v) ≥ X_f/M, §13).

## 13. Sweeping counters: the mean-field mechanism of the frontier (`compute/bcnt.c`, `compute/gaps.c`, `out/counters/`) [measured 1e8, 1e9]
c_N(v) = Σ_{d|v} occ_N(d) is the counter of v (its next successor would be c_N(v) if v occurred now); κ(v) = c_N(v)/M,
cv(v) = occ_N(v)/M, s1(v) = first successor of v. Dumps of occ and s1 come from `fc` (env FC_OCC, FC_S1).

**Counters of small values.** `counters_1e8.tsv`, `counters_1e9.tsv` (v ≤ 5000). Examples at 1e9: κ(6) = 1.717 (cv .717,
κ/cv = 2.39), κ(12) = 3.13, κ(30) = 4.06, κ(60) = 6.32, κ(210) = 7.38, κ(360) = 10.98, κ(720) = 12.68, κ(2520) = 17.34 (= max of
v ≤ 5000; 2520 sits in the valley, cv = 0.001). Primes and 4: κ = cv exactly (each occurrence uses a fresh counter value: the
odometer; coverage 1). Stationarity of κ from 1e8 to 1e9: median ratio 1.001 (v < 10), 1.012 (10 ≤ v < 100), 1.044 (100 ≤ v <
1000), 1.041 (1000 ≤ v ≤ 5000); cv is stationary only below v ≈ 100 (ratio 1.045 for 10–100, 1.67 for 100–1000, 0.26 in the valley).
So **κ(v) is stationary for v ≲ 1000 to within a few %**, and the slow drift is the extension of the profile c(d).

**Successor gaps are exponential** (`succ_gaps_1e9.tsv`, second half of the 1e9 run): mean gap = κ/cv (5.43 for v=12, 9.33 for 30,
18.1 for 60, 36.1 for 210, 157 for 720); sd/mean = 0.76 (v=6), 0.91 (12), 0.95 (30), 0.97 (60), 0.98 (210), 1.00 (720), 1.02 (1000);
median/mean → 0.69, q90/mean → 2.30. So the successors of a highly divisible v are its counter sampled at Poisson times: a
geometric thinning of the counter range with coverage cv/κ.

**Prediction of the seen profile from producers.** Independence model: each value v that occurs produces occ(v) successors
spread over its counter range. Variant P2 uses the range [s1(v), c(v)]: P(y unseen) = Π_{v: s1(v) ≤ y ≤ c(v)} (1 − occ(v)/(c(v) −
s1(v) + 1)). Variant P1 uses [0, c(v)]: exp(−Σ_{c(v)>y} occ(v)/c(v)). All values v ≤ max are used. Measured seen fraction vs
predictions (`seenpred_1e9.tsv`, bins of y/M of width 0.1; M = 663,902):

| y/M | 8.0 | 9.0 | 10.0 | 11.0 | 12.0 | 13.0 | 14.0 | 15.0 | 16.0 | 18.0 | 20.0 | 22.0 | 25.0 | 28.0 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| measured | .9997 | .9943 | .9677 | .8991 | .7990 | .6838 | .5441 | .4285 | .3134 | .1750 | .0935 | .0501 | .0181 | .0035 |
| P2 | .9997 | .9948 | .9714 | .9062 | .8070 | .6812 | .5502 | .4305 | .3292 | .1786 | .0937 | .0467 | .0151 | .0042 |
| P1 | .9992 | .9895 | .9537 | .8692 | .7561 | .6253 | .4964 | .3827 | .2873 | .1548 | .0800 | .0393 | .0124 | .0033 |

At 1e8 (M = 107,925) the same comparison gives, at y/M = 8, 10, 12, 14, 16, 18, 20: measured .989, .854, .573, .322, .161, .076, .035
against P2 .990, .856, .575, .325, .163, .074, .031.
* **P2 reproduces the whole frontier to within ±0.01–0.02 absolute at both N**, including the onset of gaps near y/M ≈ 7.5
  (X_f/M = 7.1 at 1e9, 5.9 at 1e8) and the tail out to max/M ≈ 38 (1e9) / 29 (1e8).
* The expected number of landings per integer at level y (the column sum_rates_v2) falls from ≈ 8 at y/M = 8 through 1 at
  y/M ≈ 13 to 0.1 at y/M ≈ 20. The frontier X_f sits where this landing density is about ln(#integers in the window), as for
  independent Poisson throws.
**At 1e10** (M = 4,292,299; dumps from `fc` with FC_OCC/FC_S1; `counters_1e10.tsv`, `seenpred_1e10.tsv`) [measured]:
* κ is still stationary: the median ratio κ(1e10)/κ(1e9) is 1.002 (v < 10), 1.011 (10–100), 1.031 (100–1000) and 1.038 (1000–5000).
  Examples: κ(6) = 1.719, κ(12) = 3.141, κ(60) = 6.359, κ(720) = 12.94, κ(2520) = 17.87 (still the maximum for v ≤ 5000).
  c(v) = occ/M is stationary only for v ≲ 100 (median ratio 1.003, 1.030, 1.225, 2.81 by the same ranges): the valley is filling in.
* The P2 prediction again matches the measured seen fraction, to within ±0.008 everywhere. At y/M = 10, 12, 14, 16, 18, 20, 25, 30, 35:
  measured .998, .946, .765, .527, .325, .196, .046, .010, .0018; P2 .998, .947, .767, .530, .333, .196, .046, .009, .0015.
  The frontier has moved out in units of M (50% seen at y/M ≈ 14.5 at 1e9, ≈ 16.2 at 1e10; X_f/M = 8.2, max/M = 49.1), and the
  independence law follows it.
* Caveat: the model takes the producers' counter ranges and multiplicities as input, so it tests **independence** (landings
  behave like Poisson throws at the given density), not the density itself. Producers v ≤ 1000 contribute nothing above y/M ≈ 13;
  the whole frontier is produced by bulk values (v > 1000, with κ(v) ≥ 8).

## 14. The 1^k seed: exit from the odometer window (`compute/odo.c`, `out/odometer/odometer.txt`) [measured k = 10, 30, 100, 300; exact statements are proved patterns observed for all four k]
**State at exit.** The first value > 2k appears at T = k² + k + 1 (exactly, all k). At that moment occ(1) = k, occ(k) = 1 and
**every value in (k, 2k] has occurred exactly k times** (min = max = k). The exit value is 2k+1, produced by its predecessor 2k
(c(2k) = k ones + 1 (for k) + k (for 2k) = 2k+1). Terms just before exit (k = 10): … 18 19 18 20 19 19 20 20 21.

**Second sweep (phase 2).** 2k+1 has no proper divisor > 1 among the values (all ≤ (2k+1)/3 < k), so it behaves as a new renewal
value: k=10: 21 | 11 21 12 21 13 21 14 21 … 20 21 then 22 22 23 11 22 25 11 23 12 22 27 … Each k+i now has k+1 occurrences, so its
successor is k + (k+1) = 2k+1, and 2k+1's j-th occurrence is followed by k+j: **a second odometer pass over the window, driven
by 2k+1, of length ≈ 2k.** Then values in (2k, 4k] start to interact (2k+2 = 2(k+1) has proper divisor k+1, etc.) and the regular
pattern breaks within O(k) steps.

**Events after exit** (t − T): first value in (2k, 3k]: 2 (all k). First value > 3k: 43, 185, 934, 2,965 for k = 10, 30, 100, 300
(= 4.3k, 6.2k, 9.3k, 9.9k; growth exponent in k between 1.0 and 1.35). First value > 4k: 110, 575, 2,689, 9,228 (= 11k, 19k, 27k, 31k). First new prime > 2k: 22 (23),
0 (61), 223 (211), 0 (601 itself). The first "atom" beyond the window (a first occurrence without proper divisors > 1) is the
exit value 2k+1 itself, every time.

**Timeline in units of k and k²** (k = 100 / k = 300; per window of k²/2 steps): at t − T = 1, 3, 5, 10 k²:
* max/k: 5.57/5.73, 8.83/8.99, 13.6/14.5, 22.4/27.0;
* first missing ≥ k+1, divided by k: 4.34/4.42, 5.25/5.88, 6.69/8.24, 11.95/13.63;
* m(r)/k (r = k+1): 1.99/2.08, 2.62/2.76, 3.17/3.38, 4.27/4.69;
* share of terms in (k,2k]: .29/.29, .20/.20, .15/.15, .12/.12;
* share > 4k: .03/.03, .20/.20, .36/.36, .57/.57.
**The post-exit dynamics has a scaling limit** in the variables (t − T)/k², y/k: the shares coincide to 2 digits for k = 100 and
300, and max, first missing and m(r) agree to 10–20% (slowly increasing with k, as in the true sequence). New primes per k²/2
window: ≈ 0.1 k (k = 100: 5–15; k = 300: 13–37), after a burst of ≈ k/3 in the first half-k² window (the window (2k, 4k]
contains ~k/ln k primes that are discovered quickly).

## 15. proj_S support (`compute/projS.c`, `out/projS/`) [measured ≤ 1e9]
Rule (notes/05 §3): c(n+1) = #{j ≤ n : g_S(c(j)) | g_S(c(n))}, g_S = S-smooth part; classes = S-smooth numbers; streaming with
exponent-vector indexing. Validated against `compute/variants/var.c` (proj with param = largest prime of S; identical first
40 terms for S = {2,3}). 1e9 terms in ~100 s per S. As in 05, the values form a linear front (max ≈ 0.99·N).

**(i) Coprime terms** (`s*_1e9_decades.tsv`). Fraction of terms coprime to S per decade, from [1e5,1e6) to [1e8,1e9):
| S | δ(S) | 1e5 | 1e6 | 1e7 | 1e8 | longest coprime-free stretch per decade 1e2 … 1e8 |
|---|---|---|---|---|---|---|
| {2,3} | .33333 | .33998 | .33989 | .33988 | .33987 | 10, 15, 17, 19, 21, 23, 26 |
| {2,3,5} | .26667 | .27221 | .27219 | .27206 | .27206 | 21, 23, 27, 29, 36, 40, 41 |
| {2,3,5,7} | .22857 | .23338 | .23256 | .23251 | .23248 | 17, 24, 35, 41, 45, 50, 59 |
| {3,5,7} | .45714 | .46299 | .46339 | .46340 | .46340 | 11, 10, 14, 15, 19, 19, 22 |
The coprime fraction is stationary, a constant +0.4–0.7 points above δ. **The longest coprime-free stretch grows by ≈ 2–4 per
decade (logarithmically)**, and is markedly SHORTER than for i.i.d. trials with success probability δ (which would give ≈ 48,
62, 73, 32 for a decade of length 9e8): coprime-free runs are suppressed, not enhanced.

**(ii) Occupation of classes vs the Step-1 bound** (`s*_1e9_classes.tsv`, N = 1e9). h(s)·s/(δN) — the g_S(uniform integer)
prediction is P(class = s) = δ/s — lies in [0.85, 1.05] ({2,3}), [0.82, 1.09] ({2,3,5}), [0.81, 1.13] ({2,3,5,7}), [0.92, 1.03]
({3,5,7}) over all classes with h ≥ 100. Pure prime powers sit slightly above 1 (1.00–1.04), mixed classes slightly below (6:
0.93, 12: 0.89 for {2,3}). Ratio h(s)/(κ·Π(s) + P/δ) (κ = 1/δ − 1, Π(s) = Σ of h over proper divisors): largest for the prime
classes: s = 2: 0.247, s = 3: 0.171 ({2,3}); {2,3,5}: 0.178 (s=2); {2,3,5,7}: 0.145 (s=2); {3,5,7}: 0.273 (s=3). It decays fast
with s (≈ 0 for large s). **The bound is never tight: off by a factor ≥ 4, closest at the smallest prime classes.** This is
expected: Step 1 is proved under "no coprime terms after T", which the real dynamics never approaches.

**(iii) Transition kernel on classes** (`s*_1e9_kernel.tsv`, second half, exponents capped at 2). For {2,3}: the marginal successor
law differs from g_S(uniform) by TV = 0.015; P(next coprime | current class) ranges 0.326–0.366 (row TV to the marginal ≤ 0.04;
largest deviation for current class (1,0), i.e. v_2 = 1, v_3 = 0: P(next coprime) = 0.353). {2,3,5}: marginal TV 0.012; {2,3,5,7}:
0.010; {3,5,7}: 0.007. **The class chain is very close to i.i.d. g_S(uniform) successors**: memory is weak (a few % in TV) and the
stationary law is δ/s within ±15%. There is a weak positive bias towards coprime successors after classes with small 2-adic
valuation.

**(iv) Adversarial seeds for proj_{2,3}** (`seeds23_*.tsv`, `hillclimb23.txt`). All 27,930 seeds of length ≤ 3 with entries ≤ 30
plus 20,000 random seeds of length 4–6, at N = 1e5: coprime fraction in (N/2, N] ∈ [0.3351, 0.3457] (median 0.3399); longest
coprime-free stretch ≤ 25; the first coprime term never later than index 19. 63 structured seeds to 1e7 (k copies of each of 6, 12,
18, 24, 36, 72, 144, 216, 1296, 6^6, 2^20, 3^12, 2^10·3^6 for k ≤ 1000; 6,12,…,6k; 1^k up to k = 10^4; all 306 numbers 2^a3^b
< 1e9; 2,4,…,2000 with 3,6,…,3000): coprime fraction 0.3396–0.3402; longest stretch
19–26. A genetic hill-climb (25 generations × 200 seeds of length ≤ 6) reached 0.3354 at 1e5, which regresses to 0.3397 at 1e7
(longest 21). **No seed traps proj_{2,3} away from the units or even makes coprime terms rarer than δ.** (Seeds that agree in their
class multiset and last class give identical sequences, since the rule only sees classes.)

## 16. Mean-field fixed point (`compute/mf/mf.py` stationary, `compute/mf/mfm.py` history-aware; output `compute/mf/*.tsv`)
Implementation of notes/04 §18.5 with one unknown, the small-value profile c(d) = occ(d)/M (d = 3..3000), heights x = y/M, R = dN/dM.
* MF1: each step the current term is either a small value j (probability c(j)/r, r = N/M), which lands at κ(j) = Σ_{d|j, d≥3} c(d);
  or a bulk integer. A bulk integer is prime with probability 1/ln(xM) and then lands on a small value. Otherwise it is a random
  composite Y and lands at K(Y) = Σ_{d|Y, 3≤d≤3000} c(d), sampled on 2·10^5 consecutive integers near 10^9.
* MF2: s(x) = 1 − exp(−H(x)), where H counts the landings per integer from the past (independent Poisson landings).
* MF5: 1/R = ∫ λ(1 − s)/ln(xM) dx, i.e. dM/dN = rate of landing on unseen primes.
* MF3: a prime discovered at height x0 drifts down as x0·e^{−a} (a = age in ln M, cf. §9.1 A3) and collects Poisson(R∫λ) revisits.
  G(k) = P(1 + revisits ≥ k), by Monte Carlo over ages and discovery heights.
* MF4: c(j) = G(j−2)(1 + ε(j)). Here ε(j), the 2q-family correction, is an INPUT taken from the 1e9 data (1.6% at j=4, 20% at j=100);
  the 4-family and other ε are folded into it.

**Stationary fixed point** (`mf.py`: λ frozen in x-units over the past, H(x) = R∫_x^∞ λ(ξ)/ξ dξ, r = βR with β = dlnM/dlnN = 0.81,
evaluated at M = 663,902):
* It **exists and is attracting**. Started from the measured c it converges in about 5 iterations. Started from a perturbed c
  (×(1 ± 25%) noise and −20% on j < 60; c(4..6) = .54, .41, .54) it returns within MC noise in about 8 iterations.
* At the fixed point: c(4), c(5), c(6) = 0.819, 0.740, 0.691 (measured 0.840, 0.765, 0.717: low by 2.5–3.6%); G(2) = 0.806 (meas.
  0.826); G(10) = 0.510 (0.531); G(100) = 0.208 (0.221); G(1000) = 0.029 (0.014: old primes over-revisited, see below).
* X_f/M = 7.62 (meas. 7.11); max/M = 48.8 (meas. 37.8); R = 2,550 (measured dN/dM at N ≈ 1e9: ≈ 1,900); r = 2,070 (meas. 1,506).
* Seen profile at y/M = 10, 12, 14, 16, 20, 25: predicted .985, .873, .646, .408, .153, .043; measured .968, .799, .544, .313, .094, .018.
  The stationary frontier is too far out by ≈ 1.2·M: it assumes the past landing law reached as high (in units of M) as today's,
  whereas the real frontier/M was lower in the past (§9). Compare §13, where the producer-based independence test with the TRUE
  history matches to ±0.01.

**History-aware (marching) mean field** (`mfm.py`, started at N = 1e7 from the measured c; stationary pre-history before it; step
Δ ln M = 0.1; R from the instantaneous unseen-prime landing rate; N integrated as N += R dM; `mf/mfm_from1e7.tsv`):

| M | model N | model N/M | model R | model X_f/M | model max/M | model c4 / c5 / c6 | measured at this M: N, N/M, X_f/M, max/M |
|---|---|---|---|---|---|---|---|
| 18,679 | 1.0e7 | 535 | 1,697 | 7.06 | 30.2 | .836/.763/.714 (input) | 1e7, 535, 5.31, 23.7 |
| ≈1.0e5 | 9.3e7 | 1,009 | 1,061 | 5.50 | 31.2 | .856/.772/.714 | ≈9.3e7, 927, 5.93, 29.4 |
| ≈6.8e5 | 7.8e8 | 1,140 | 1,290 | 5.52 | 31.9 | .868/.789/.735 | ≈1.03e9, 1,506, 7.11, 37.8 |
| ≈4.3e6 (5.05e6) | 7.7e9 | 1,534 | 1,783 | 6.06 | 35.4 | .871/.795/.742 | 1e10, 2,330, 8.18, 49.1 |

* **The drift is reproduced qualitatively but not quantitatively.** In the model R = dN/dM GROWS: 1,061 → 1,783 between
  M = 1e5 and 5e6, against 1,227 → 2,690 measured over the same M range (×1.68 vs ×2.2). Fitting N/M ∝ (log N)^k over
  M ≈ 1e5 → 5e6 gives k ≈ 1.9 in the model and k ≈ 4.1 in the data; a stationary scaling would give k = 1 (M ≍ N/log N).
* The model's frontier (X_f/M 5.5 → 6.1) and max/M (31 → 35) grow too slowly (data: 5.9 → 8.2 and 29 → 49). Its c(4..6) are
  3–4% too high (0.87 vs 0.84), whereas the stationary version is 3% too low.
* So a closed one-function mean field built from MF1–MF5 has an attracting fixed point within a few percent of the measured
  small-value constants. It explains why M grows slower than N/log N: the profile of counters extends, R increases, and the
  frontier moves out in units of M. But it under-predicts the speed of that extension by about a factor 2 in the log-exponent.
* Missing pieces I would test next: (a) the bulk "current term" is not a uniform random composite — discoverers are highly
  divisible (§12), and the landing law of terms that land high is K of terms that themselves landed high (correlation along the
  chain); (b) ε(j) is taken from data instead of being modelled (2q, 4 families); (c) old primes (G(k) for k ≥ 1000) are
  over-revisited by a factor 2 because the λ-mass at x → 0 is smeared; (d) β and the pre-history are approximations.

## 17. Numerical check of the §23 proof candidate (notes/04 §23) (`compute/thm.c`, `compute/omwin.c`, `out/thm/`) [measured ≤ 1e9]
**No violation of any exact statement was found.**

**(1) Window counter lemma** (`window_lemma.tsv`). For windows (T, N] with T = N^0.8 and T = N/2, N = 1e6, 1e7, 1e8, 1e9−1, for every value
v with h(v) > 0 (32k … 10.0M values per window), and Φ ∈ {Ω < K : K = 2, 3, 4, 6, 8} ∪ {primes and 1} ∪ {coprime to 30}:
* the counter range R(v) = (c_T(v), c_N(v)] has length exactly h + P (0 mismatches);
* **#(Φ ∩ R(v)) ≤ P(v) + x(v): 0 violations in 112 (window, Φ) combinations**. Equality is attained (max of #(Φ∩R) − (P+x) = 0 in
  every combination; e.g. primes and the odometers). Mean slack (P + x − #(Φ∩R))/|R|: 0.76–0.85 for Ω<2, 0.52–0.66 (Ω<3), 0.30–0.43
  (Ω<4), 0.07–0.13 (Ω<6), 0.015–0.032 (Ω<8), 0.64–0.68 (coprime to 30).
* κ(c) = max non-Φ fraction over intervals of length c inside [1, W] (W = 5.0e7 ⊇ all counter ranges): Ω<2 .967/.949 (c = 1e3/1e4), Ω<3
  .802/.780, Ω<4 .568/.542, Ω<6 .209/.186, Ω<8 .065/.051, coprime to 30 .734/.733.
* Derived inequality h ≤ (κ/(1−κ))P + (c + x)/(1−κ): **0 violations**. Max ratio h/bound at N ≈ 1e9: 0.91–0.97 (Ω<6, Ω<8), 0.88–0.99
  (coprime to 30), 0.40 (Ω<2), 0.67–0.69 (Ω<3), 0.79–0.81 (Ω<4); smaller at smaller N (e.g. at 1e6, T = N^0.8: 0.63/0.71 with c = 1e3 and 0.19/0.22 with c = 1e4 for Ω<6/Ω<8). The
  bound is nearly attained by the odometers (primes, 4: P = 0, outputs are consecutive integers, so x/(1−κ) is the extreme case).

**(2) Theorem E** (`theoremE.tsv`, ε = 0.05, 0.10, 0.15, δ = 0.01). At every N ≤ 1e9, (I) holds with A(N, ε) = 1.0000: all terms are
≤ N^{0.85} (max F = N^{0.82} at 1e9). (II) fails at these N: B = max_{d < N^{1−2ε}} occ_N(d) = occ_N(3) = 3,441 … 663,902, below N^{1−ε−δ}
= 1.1e5 … 2.9e8. Heavy values (occ_N(d) > N^{1−ε}/τ_max, τ_max = 96, 180, 288, 480): 0 / 3 / 31 at 1e6 … 0 / 38 / 363 at 1e9, all of them
small (< N^{1−2ε}). So H′ = ∅ and the pair count is 0 ≤ |H′|² trivially. The pigeonhole step (F(n+1) > V ⇒ some d | F(n) with
occ_n(d) ≥ F(n+1)/τ(F(n))) was checked for every n but is **vacuous at these N** (no F(n+1) > N^{1−ε} for ε ≥ 0.05; it is in any case
an identity: a sum of τ terms). Pair-injectivity (U7) is the strict monotonicity of successors: 0 violations in 1e9 steps (§4).
At accessible N, Theorem E's inequalities hold but are only tested in the (I) branch.

**(3) Theorem F's conclusion** (`theoremF.tsv`): #{n ∈ (N^0.8, N] : Ω(F(n)) < K}

| K | 1e6 | 1e7 | 1e8 | 1e9 | share at 1e9 | exponent 1e6→1e9 |
|---|---|---|---|---|---|---|
| 1 | 0 | 0 | 0 | 0 | 0 | – |
| 2 | 134,876 | 1,154,459 | 9,971,438 | 87,025,940 | .088 | 0.936 |
| 3 | 393,544 | 3,599,483 | 32,894,626 | 301,090,330 | .306 | 0.961 |
| 4 | 628,610 | 6,028,624 | 57,473,736 | 546,292,816 | .555 | 0.979 |
| 5 | 780,979 | 7,708,093 | 75,507,228 | 736,221,021 | .748 | 0.991 |
| 6 | 863,155 | 8,668,090 | 86,289,417 | 854,478,324 | .868 | 0.999 |

(K = 2 is "F(n) prime": share ≈ 1/log F; exponents < 1 only through the log factors.) The theorem asks for ≥ N^{0.1}; the real
count is ≈ N^{0.94–1.0}.

**(4) Lemma 23.2 shape** (`lemma232_windows.tsv`, segmented Ω sieve over [1, 1e9]): maximum fraction of m with Ω(m) ≥ K over all
intervals of length L, against the global density on [1, 1e9]:

| K | global density | max over L = 1e3 | max over L = 1e4 |
|---|---|---|---|
| 6 | .195 | .232 | .210 |
| 8 | .0527 | .075 | .060 |
| 10 | .0129 | .024 | .016 |
| 12 | .0030 | .009 | .0047 |

The worst short window exceeds the global density by a factor 1.1–1.2 (K = 6) up to 3 (K = 12, L = 1e3). As K grows the excess
comes from small-number fluctuations (9 hits in 1e3). Consistent with the lemma's shape: uniform density in all windows of
polynomial length.

**(5) Closing-step quantity** (`smallcount.tsv`): #{m ≤ N : F(m) ≤ V} for V = 10, 100, 1e3, 1e4 at N = 1e6 … 1e9:
20,520 / 120,410 / 280,430 / 881,528 (1e6); 109,646 / 686,352 / 1,558,955 / 4,189,798 (1e7); 635,093 / 4,140,176 / 12,030,265 /
16,846,062 (1e8); 3,913,689 / 26,238,374 / 94,791,482 / 112,809,910 (1e9). Ratio to M = m(3): V = 10: 5.96, 5.87, 5.89, 5.90 (∝ M,
stationary); V = 100: 35.0, 36.7, 38.4, 39.5 (∝ M with a slow drift); V = 1e3, 1e4: not yet in the stationary regime (V = 1e4 was in
the bulk at N = 1e6). Growth law [measured]: #{m ≤ N : F(m) ≤ V} ≈ C(V)·M(N), C(10) = 5.9, C(100) ≈ 38; it grows like
N/(log N)^4, i.e. without bound (under the counter-hypothesis it would stay bounded).

## 18. Fuzzing the abstract lemmas of §23 (`compute/fuzzE.c`, `compute/chain.py`, `compute/dens.c`, `out/fuzz/`)
**No violation of any of the tested statements.**

**(a) Theorem E as an abstract statement** (`fuzzE_2e5.tsv`). Synthetic sequences a(0..N), N = 2·10^5, satisfying the four axioms
(a ≥ 1, a(n) ≤ n+1, distinct pairs, a(n+1) ≤ Σ_{d|a(n)} occ_n(d); successors are forced legal by stepping down to an unused pair).
Strategies: the true rule (the maximal legal choice); random down-choice (p = .1, .5, 1); a cap at N^{0.5}, N^{0.7}, N^{0.85}; the largest
multiple of a hub h0 ∈ {6, 30, 210, N^{0.5}, N^{0.6}}; the largest of a hub block; the largest value with no prime factor < 11; and
"keep small values rare" (values < N^{0.2} may occur at most 2, 10, 50 times while a larger choice exists). Finite chain checked for
every (Y, D) on a grid (Y = N^{0.3…0.9}, D = 2, N^{0.1}, …): B = {n : a(n+1) > Y}, τ_max, H = Y/τ_max, Hv = {d : occ_N(d) > H}.
* E1 (each n ∈ B has a divisor d | a(n) with occ_n(d) > H), E2 (|Hv| ≤ (N+1)/H), E3 (a(n) ∈ H′ = {dk : d ∈ Hv, d ≥ D, k ≤ (N+1)/D}),
  E4 (|B2| ≤ |H′|²), E5 (|B2| ≥ 2|B| − N − 1): **0 violations in 608 (strategy, parameter, Y, D) combinations**.
* **The extremal trade-off.** For D ≥ N^{0.2} = 11, every sequence with a single large term (|B| > 0) had a heavy value below D:
  in no case was the branch "no small heavy value" reached with B ≠ ∅. The non-vacuous branch E3–E4 is reached only for D = 2 or 3
  (heavy values ≥ 2 or ≥ 3; 31 combinations, e.g. true rule, Y = N^{0.45}: |B|/N = 0.75, |H′| = 1.7e5, |B2| = 1.15e5 ≤ |H′|² = 3e10).
  There |H′| ≈ N, so the pair bound has enormous slack. With D = 3 the "keep small values rare" strategy reached |B|/N = 0.14 at
  Y = N^{0.6}. **Large terms always come with a frequently repeated small divisor**: in every strategy, building large counters
  required small values to recur, and the true rule is itself the maximal legal choice.

**(b) Chain induction of Theorem F Step 2** (`chain.tsv`; V = 1e3, 1e5, 1e6; κ = θ/H_V, θ = 0.1, 0.5, 0.9, 0.99). The maximal solution is
linear in a, so the worst case is a point mass a = δ_u, giving h(uw) = Γ(w) with Γ(1) = 1 and Γ(w) = κ Σ_{w′|w, w′<w} Γ(w′). Claims
(S_x = (Σ_{v≤x} a(v)/v)/(1 − κH_x)):
* C1 Σ h/v ≤ (Σ a/v)/(1 − κH_V): worst ratio 0.983 (V = 1e6, θ = 0.1); 0.772, 0.217, 0.023 for θ = 0.5, 0.9, 0.99.
* C2 Σ_{v≤V} h ≤ V·S_V: worst 1 − θ (attained at u = V).
* C3 h(d) ≤ d·S_d: worst 0.990, 0.948, 0.906, 0.897 (at w = 1, i.e. h(u) = a(u): tight as κ → 0).
* For a ≡ 1 on [2, V]: ratios 0.94, 0.07, 0.99 (C1, C2, C3) at θ = 0.1.
All ratios are < 1. The harmonic form is valid as stated, with the least slack at small κ (it is an equality to first order in κ).

**(c) Density lemma, finite form** (`density_lemma.txt`, N = 10^7).
* For every m ≤ 1e7 with Ω(m) ≥ K (K = 4, 6, 8, 10, 12, 16, 20) and every k ≤ K, the product d of the k smallest prime factors satisfies
  d ≤ m^{k/Ω(m)} ≤ (N+1)^{k/K}. This was 33.9M checks with 0 violations; the maximum of d/(N+1)^{k/K} is 1.0000, attained by prime
  powers near N.
* Interval count, #{m ∈ I : Ω(m) ≥ K} ≤ Σ_{d ≤ (N+1)^{k/K}, Ω(d) = k} (|I|/d + 1): 200 random intervals each for |I| = 1e3, 1e4, 1e5,
  K = 4…12, k ≤ K/2. 0 violations; max LHS/RHS = 0.31 (K = 4, k = 1). The union bound is loose by a factor 3–10.

**(d) Arithmetic of the closing step.** τ(x) ≤ 2^{Ω(x)} for all x ≤ 1e7: 0 violations. log₂ V(K) with V(K) = max{2 + τ(x)(2Jτ(x))^{Ω(x)} :
Ω(x) < K}:
* Over x ≤ 1e7, for K = 4, 6, 8: 15.0, 35.0, 63.0 (J = 1) and 25.0, 51.6, 86.3 (J = 10). The maxima sit at the primorials 30, 2310,
  510510, i.e. the squarefree extremal value 2 + 2^{K−1}(2J·2^{K−1})^{K−1}, whose log₂ is (K−1)(K + log₂ 2J).
* For K ≥ 10 the range x ≤ 1e7 cannot reach the extremal x (Ω = K − 1 squarefree exceeds 1e7). The general maximum is the
  squarefree formula: log₂ V(K) = K² + O(K log J), consistent with exp(O(K²)) (the constant depends on J).

## 19. The 10^11 run: test of the mean-field prediction (`compute/fc2.c`, `out/1e11/`) [measured ≤ 1e11]
Memory-lean simulator (`fc2.c`: smallest prime factor as a 16-bit index into the primes < 65536; 15 GB at cap 2.5e9),
cross-checked against `fc` at 1e7, 1e9 and 1e10 (identical m3, m4, m5, X_f, max, D). Finished 2026-12-05 09:26 JST.

| N | m3 | m4 | m5 | X_f | max | D (distinct values) | max 3-gap | mean F |
|---|---|---|---|---|---|---|---|---|
| 1e10 | 4,292,299 | 3,611,547 | 3,293,717 | 35,100,187 | 210,632,240 | 73,225,430 | 40,372 | 5,969,614 |
| 2e10 | 7,585,343 | 6,388,675 | 5,828,068 | 62,214,522 | 390,411,337 | 134,077,289 | 44,647 | 10,634,564 |
| 5e10 | 16,193,113 | 13,649,765 | 12,453,873 | 131,546,308 | 904,985,989 | 299,236,249 | 58,491 | 22,921,539 |
| 1e11 | 28,844,936 | 24,326,960 | 22,196,547 | 251,292,694 | 1,765,983,555 | 550,618,952 | 82,848 | 41,115,039 |

Against the mean-field prediction made before the run (notes/06, top summary):

| quantity | predicted | measured at 1e11 | |
|---|---|---|---|
| m3 | 2.88e7 ± 3% | 2.8845e7 | +0.2% |
| X_f | ≈ 2.6e8 | 2.513e8 | −3.3% |
| D | ≈ 5.5e8 | 5.506e8 | +0.1% |
| c(4) = m4/m3 | .843–.847 | .8434 | in range |
| c(5) = m5/m3 | ≈ .771 | .7695 | −0.2% |
| X_f/m3 | ≈ 8.7 | 8.712 | |
| N/m3 | ≈ 3,470 | 3,466.8 | |
| decade ratio of N/m3 | ≈ 1.50 | 3466.8/2329.8 = 1.488 | |
| G(2) | ≈ .831 | not measured (needs prime multiplicities) | |

Every measured prediction holds to within its stated tolerance; X_f is at the low edge (−3.3%). The N/(log N)^4 law continues:
the ratio 1.488 for 1e10 → 1e11 compares with (ln 1e11/ln 1e10)^4.1 = 1.48.

### 19.1 Checkpoint-by-checkpoint against the MF trajectory (notes/06) (`compute/fc2.c`, `out/1e11/checkpoints.tsv`, `summary.txt`, `mult_1e11.tsv`; prediction `compute/model/out/mf2q_1e9_1e11.tsv`, notes/06 2.6) [measured ≤ 1e11]

MF = the MF-2q trajectory started from the true prefix at 1e9 (no refit); values at 2e10 and 5e10 are
log-interpolated between its rows.

| N | m3 data / MF | X_f data / MF raw | D data / MF | c(4) data / MF | c(5) data / MF | X_f/m3 data / MF | N/m3 data / MF |
|---|---|---|---|---|---|---|---|
| 1e10 | 4,292,299 / 4,320,982 (+0.67%) | 35.10M / 33.71M (−4.0%) | 73.23M / 73.87M (+0.9%) | .8414 / .8448 | .7674 / .7679 | 8.18 / 7.80 | 2,330 / 2,314 |
| 2e10 | 7,585,343 / 7,634,686 (+0.65%) | 62.21M / 61.46M (−1.2%) | 134.1M / 135.1M (+0.8%) | .8422 / .8453 | .7683 / .7685 | 8.20 / 8.06 | 2,637 / 2,620 |
| 5e10 | 16,193,113 / 16,214,932 (+0.13%) | 131.5M / 136.6M (+3.9%) | 299.2M / 299.9M (+0.2%) | .8429 / .8458 | .7691 / .7698 | 8.12 / 8.43 | 3,088 / 3,084 |
| 1e11 | 28,844,936 / 28,751,886 (−0.32%) | 251.3M / 249.3M (−0.8%) | 550.6M / 549.3M (−0.2%) | .8434 / .8466 | .7695 / .7706 | 8.71 / 8.67 | 3,467 / 3,478 |

Further 1e11 profile constants (data / MF): c(6) = .7215 / .7206, c(10) = .6161 / .6135, c(100) = .3052 / .3038.
Decade ratio of N/m3 from 1e10 to 1e11: 1.488 (predicted 1.50; previous decades 1.84, 1.73, 1.62, 1.55).
Max value at 1e11: 1,765,983,555; F(1e11) = 28,848,338. G(2) is not in the checkpoint output and was not measured.

Verdict on the published prediction (06 2.6, made before the run):
- m3 = 2.88e7 ± 3%: held (28,844,936, +0.16% from the headline value).
- D = 5.5e8: held (5.506e8).
- X_f: the raw MF value 2.50e8 held (−0.8%); the "+4% corrected" 2.6e8 was 3.2% too high. The 4% lag seen at 1e10 was
  not systematic: X_f is a step function and its gap to MF changes sign between checkpoints (−4.0%, −1.2%, +3.9%, −0.8%).
- c(4): the data-trend value .843 held (.8434); the MF value .847 is 0.003 high, the same offset as at 1e10.
- c(5) = .771: held to 0.0015 (.7695).
- X_f/m3 = 8.7 and N/m3 = 3,470: held (8.71, 3,467).

## 20. Uniform multiplicity bound: data (`compute/multprof.py`, `compute/pred.c`, `out/mult/`) [measured ≤ 1e10 / ≤ 1e9]

**(1) The most frequent value is always 3.**
* At every decade N = 1e5 … 1e10 the argmax of occ_N(v) over v ≥ 3 is v = 3, and the runner-up is 4. The ratio occ(4)/occ(3)
  is 0.840, 0.846, 0.836, 0.838, 0.840, 0.841.
* Along time (all n ≤ 1e9, `dom.c`, §2 M2): occ_n(v) > occ_n(3) happened only at n = 2, 124, 129 (v = 2, 10, 8). From n = 130 on,
  no value overtakes 3, and the runner-up is 4 from n = 1374. [measured]
* Top 20 at 1e10 (`top20.tsv`): exactly v = 3, 4, 5, …, 22 in this order. occ/occ(3) = 1, .841, .767, .719, .683, .655, .632, .612,
  .595, .580, .567, .555, .544, .534, .524, .516, .508, .500, .493, .486.

**(2) Monotonicity** (`monotone.tsv`). The multiplicity is strictly decreasing in v on an initial segment that grows with N: the
first v ≥ 3 with occ(v+1) > occ(v) is v = 13, 21, 32, 87, 179, 360 at N = 1e5 … 1e10 (roughly doubling per decade, ∝ N^{0.3}).
Beyond it, about 40–48% of v ≤ 1e4 are local increases. Mean occ/occ(3) by class (`profile_classes.tsv`), 1e10, primes / 2p /
other composites: v ∈ [10,100): .404 / .408 / .378; [100,1000): .144 / .143 / .137; [1000,1e4]: .0071 / .0070 / .0061. The classes
are within a few percent of each other; primes are not special in multiplicity, only in how their successors are produced.

**(3) Predecessor structure of fixed values** (`pred_structure.tsv`, all occurrences up to 1e9). For the occurrence of v at time n+1
with predecessor x = F(n): k = occ_n(x) counting this occurrence, Q = v − 2 − k = Σ_{d | x, 1<d<x} occ_n(d), and w(x) = the smallest
seen divisor > 1 of x (it is divisibility-minimal).

| v | count | k distribution (1 / 2 / 3–10 / >10) | median k | Q = 0 share | #distinct w | max #pred with the same w | median x/n | w prime |
|---|---|---|---|---|---|---|---|---|
| 3 | 663,902 | 1 / 0 / 0 / 0 | 1 | 1.000 | 663,902 | 1 | 0.0120 | 1.000 |
| 4 | 557,389 | .016 / .984 / 0 / 0 | 2 | .984 | 548,636 | 8,754 | 0.0097 | 1.000 |
| 5 | 508,140 | .030 / .001 / .969 / 0 | 3 | .969 | 492,364 | 15,777 | 0.0086 | 1.000 |
| 6 | 476,183 | .040 / .002 / .958 / 0 | 4 | .958 | 455,987 | 20,197 | 0.0079 | 1.000 |
| 10 | 404,284 | .052 / .015 / .933 / 0 | 8 | .931 | 376,327 | 27,956 | 0.0064 | 1.000 |
| 100 | 184,318 | 0 / 0 / .007 / .993 | 98 | .805 | 148,388 | 35,910 | 0.0023 | 1.000 |

* Q = 0 (x has no seen proper divisor > 1, i.e. x is an "atom": a prime, 4, …) for 80–100% of occurrences. Then k = v − 2 exactly:
  the occurrence of v is the (v−2)-th occurrence of an atom.
* The remainder have Q > 0 and are produced by 2q-type predecessors. They all share w = 2: the max-sharing w is 2, with 8,754,
  15,777, 20,197, 27,956, 35,910 predecessors = the 2q family of §7.
* **w is always prime** (100%).
* Predecessors are small relative to n: median x/n = 0.012 for v = 3, falling to 0.002 for v = 100.

**(4) Record-setting terms** (`records.tsv`, 366 records after n = 1000). The predecessor x of a new maximum y is a highly composite
number: 3,603,600 (τ = 360), 4,324,320 (384), 7,207,200 (432), 8,648,640 (448), 16,964,640 (480) near n ≈ 1e9. Mass of y = c_n(x)
over the divisors of x:
* d = 1: 0;
* 1 < d ≤ 100: 59–62%;
* 100 < d < x: 38–41%;
* x itself: 0 (records are first visits of x).
The top three divisors are always 3, 4, 5 (occ ≈ occ(3), occ(4), occ(5)). So records are made by small-divisor mass, i.e. by the
profile c(d), carried by numbers with the most small divisors.

**(5) Checks of the new theorems.**
* **D3′: occ_N(3) ≤ π(N+1) + √N + 1.** 0 violations for every N ≤ 1e6 (exhaustive). The maximum of the ratio is 0.383 at N = 8.
  The ratio at N = 10^k: .327, .243, .179, .112, .069, .043 (k = 1…6); with π(10^k) known (10^k + 1 is composite for k ≥ 3), .028
  (1e7), .0187 (1e8), .0131 (1e9), .0094 (1e10). The bound holds with a margin that grows like π(N)/occ(3) ≈ (log N)^3: it is far from
  tight.
* **The predecessor of every 3 is a prime:** 0 exceptions among all 663,902 threes up to 1e9, including the early ones (so the
  restriction m ≥ √N is not needed in the data).

## 21. Appeared primes, W(T) and Jacobsthal-type runs (`compute/jac.c`, `out/jac/`) [measured ≤ 1e9]
W(T) = ∏_{p appeared by time T} p.

**(4) Minimal values are exactly the primes** (`minimal.tsv`). Among all composite first occurrences up to 1e9 (≈ 9.3M), the number
with **no seen prime factor is 0**, and the number with **no seen proper divisor > 1 is 0**, from n = 0 on. So the divisibility-minimal
seen values > 1 are literally the appeared primes, at every time. Every composite discovery already has a seen prime factor, and the
3s are produced exactly by prime discoveries (§3, §20).

**(1) Appeared primes** (`appeared.tsv`):

| T | m(T) | largest appeared prime P | smallest non-appeared prime q(T) | δ(T) = ∏(1−1/p) | e^{−γ}/log q | ratio | #appeared primes > q |
|---|---|---|---|---|---|---|---|
| 1e3 | 37 | 191 | 97 | .1101 | .1227 | .897 | 13 |
| 1e4 | 149 | 1,627 | 619 | .0830 | .0873 | .950 | 36 |
| 1e5 | 688 | 8,017 | 3,361 | .0658 | .0691 | .951 | 215 |
| 1e6 | 3,441 | 62,869 | 18,553 | .0542 | .0571 | .950 | 1,317 |
| 1e7 | 18,679 | 391,691 | 118,901 | .0459 | .0480 | .956 | 7,473 |
| 1e8 | 107,925 | 3,034,331 | 724,513 | .0397 | .0416 | .955 | 49,549 |
| 1e9 | 663,902 | 25,051,661 | 4,961,213 | .0349 | .0364 | .958 | 317,939 |

(points 3·10^k in the file.) m(T) = occ_T(3) exactly. q(T) ≈ 0.2·P, close to X_f (q(1e9) = 4,961,213 vs X_f = 4,719,317). δ(T) sits 4–5%
below e^{−γ}/log q: all primes < q have appeared, plus about half of the primes in [q, P] (317,939 of them at 1e9).

**(2) Runs of consecutive integers sharing a factor with W(T)** (`jacobsthal.tsv`; exact sieve over [1, N], N = T, 10T, T² up to 1e10):
* Trivially the longest run is [2, q−1], of length q − 2, because every prime below q has appeared. This initial segment dominates g(T, N)
  for every N.
* **Beyond the initial segment** (runs ending after q), the longest run lies just above q, in the partially-appeared zone
  [q, P]: 39, 57, 197, 1,107, 2,779, 26,487, 182,035 at T = 1e3 … 1e9 (≈ 0.04 q at 1e9). Here the W-coprime integers are only the
  non-appeared primes, which are sparse because about half of the primes in [q, P] have appeared.
* **Beyond the largest appeared prime P**, all primes are W-coprime and the runs are exactly the maximal prime gaps below N. For
  example T = 1e9, N = 1e10: 353 ending at 4,302,407,712 (the known maximal gap 354 after 4,302,407,359). In general ≈ (log N)²
  (≈ 0.67·(log N)²), independent of T.
* So under the counter-hypothesis, the constraint "a run of consecutive successors avoids W-coprime integers" is governed by
  q(T) ≈ X_f(T) in the initial segment (huge), by ≈ 0.04 q in [q, P], and only above P by the (log)² prime-gap scale.

**(3) Actual runs of consecutive successors** (§4, 1e9). The odometers (primes and 4) realise runs as long as their multiplicities:
v = 3: 663,902 consecutive successors 3, 4, …, 663,904; v = 4: 557,389. For non-atom composites the longest run is 78 (v = 541,166 =
2·270,583, a 2q value, at n ≈ 9.9e8, successors starting at 1,238). These runs live far below q(T), inside the initial segment
[2, q−1] where every integer shares a factor with W(T); a run there therefore costs nothing under the counter-hypothesis.

### 21.1 Why minimal values are primes: q(n)² > M_n at all times (`compute/sq.c`, `out/jac/qsq_checkpoints.tsv`, `spf_vs_q.tsv`, `prime_times.tsv`) [measured ≤ 1e9]
Here q(n) is the smallest prime not yet appeared, X_f(n) the first missing value and M_n the running maximum, all after F(0..n).
* **q(n)² > M_n for every n ≥ 1 up to 1e9: 0 failures.** The minimum of q²/M is 4.0, at n = 1 (q = 2, M = 1). For n ≥ 1000 the minimum
  is 33.0, at n = 1111.
* The same holds for X_f: X_f(n)² > M_n for every n ≥ 1, minimum 4.0 at n = 1.
* At the decades q²/M = 41.8, 236, 1184, 5442, 31888, 165286, 981457 (1e3 … 1e9). In units of m3 this is q²/(M·m3) ≈ 1.5–1.7, so
  q²/M grows like 1.5·m3. At 1e10, X_f²/M = 35,100,187²/210,632,240 = 5.85e6.
* Hence (the argument of the request) every composite x ≤ M_n has a prime factor ≤ √x < q(n), which has appeared. Minimal values
  are therefore primes at every time, with no exceptional initial segment.
* The stronger quantity: max over composite first occurrences of spf(x)/q(n), by decade of n: .40, .29, .19, .13, .062, .026, .013,
  .0052, .0023 (1e0 … 1e8). The extremes are prime squares and products near the frontier (49 at n = 189, 169 at 1183, 1681 = 41² at
  14010, 380689 = 617² at 1.02e7, 2895283 = 1663·1741 at 1.02e8). The smallest prime factor of a new composite
  is far below q (≈ 0.002 q at 1e8 and decreasing).

**First appearance of primes** (all primes p < q(1e9) = 4,961,213 have appeared; t(p) = first index):

| p range | #primes | median t/p | max t/p | max t/p^1.1 | max t/p^1.2 | median log(t/p)/log log p | max | p attaining max t/p |
|---|---|---|---|---|---|---|---|---|
| [10, 100) | 21 | 3.95 | 14.3 | 9.06 | 5.81 | 1.12 | 1.80 | 97 |
| [100, 1e3) | 143 | 9.86 | 24.7 | 13.4 | 7.67 | 1.25 | 1.84 | 839 |
| [1e3, 1e4) | 1,061 | 19.6 | 50.3 | 20.1 | 8.29 | 1.39 | 1.78 | 9551 |
| [1e4, 1e5) | 8,363 | 35.2 | 104.6 | 33.3 | 10.6 | 1.50 | 1.91 | 92927 |
| [1e5, 1e6) | 68,906 | 59.5 | 164.0 | 41.6 | 11.1 | 1.59 | 1.96 | 913573 |
| [1e6, 4.96e6) | 267,465 | 83.7 | 219.4 | 47.8 | 10.5 | 1.64 | 1.98 | 4188671 |

* Empirical law [measured to p ≈ 5e6]: **t(p) ≤ p·(log p)^2** for every prime in range (the max exponent b in t = p (log p)^b is 1.98),
  with median ≈ p (log p)^{1.6}. Equivalently t(p)/p^{1.2} stays ≤ 11.
* The theorem's bound k^{C log log k} is far above this: the truth is polynomial with exponent 1 + o(1), with a (log)^{≤2} factor.
* Consistency check: the primes that appear last are those at the frontier, and for them t/p ≈ N/X_f(N): 77, 101, 156, 212 at N = 1e6 …
  1e9 (the max t/p column: 164 for p < 1e6, 219 for p < 4.96e6) and 285 at 1e10. Fitting N/X_f ∝ (log N)^b over 1e9 → 1e10 gives b ≈ 2.8,
  over 1e6 → 1e9 b ≈ 2.5. So **"t(p) ≤ p (log p)^2" is measured to p ≈ 5e6 but should not be extrapolated**: at the frontier the
  log-exponent creeps up (the drift of §1/§9).
