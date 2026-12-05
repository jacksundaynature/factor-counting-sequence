> Public-export note: these are working notes written by AI instances. "Refereed" in them means checked by
> a second AI instance, not by a human referee. The top-level README gives the current status of each result.

# 05 — Variants: the scheme a(n+1) = #{j <= n : a(j) R a(n)} for other relations R

Author: notes/05 (2026-12-04). Labels: **[proved]** = complete proof in this file;
**[measured <= N]** = simulation; **[conj]** = conjecture or heuristic.
Code: `compute/variants/var.c` is the generic simulator (`var VARIANT N [seed] [param]`; see the header for the
variant list). `compute/variants/test_projB.py` checks the lemmas of section 3 numerically.

**Summary.**
1. Catalogue (section 1). Most relations are trivial, degenerate or trivially false. The original-like ones (renewal
   value 3, zero density) are: squarefree, gcd > 1, the Boolean lattice, rad-inclusion, a(j) | 2a(n), and the depth
   family for k >= 1.
2. Provable family (section 3). In proj_S, divisibility is seen only through the S-part. It satisfies the conjecture
   for every finite S (Thm 3.3, Lean) and for every infinite S with sum_{p in S} 1/p < inf (Thm 3.5).
   - The proof uses no equidistribution: a bootstrapped counter-visit density bound plus the size bound class(y) <= y.
   - It needs a tight class map: almost all integers have small class (criterion (A)-(C), section 3.4). An injective
     enumeration, like divisibility itself, can never satisfy it.
3. Where it breaks (sections 3.4-3.7, 6). The boundary is Euler's sum 1/p = inf. Divergent-S worlds and the original
   renew at zero density, so a proof must make landings hit a density-zero target set. Depth-restricted divisibility
   breaks already at depth 1.
4. Fake worlds (section 5). No non-degenerate provably false world is known; a fake world must be non-tight.

## 0. General scheme (index form)

Let (X, <=) be a preorder and e : {1,2,...} -> X a map, the "enumeration". Index form: c(0) = seed, and

    c(n+1) = #{ j <= n : e(c(j)) <= e(c(n)) },        x_n := e(c(n)).

The original problem is X = (N, |) with e = id. Write K_n(x) = #{j <= n : x_j <= x} (the counter of x).
The following hold for every reflexive relation [proved, one line each, identical to REPORT 2.3]:

- G1 (unit steps): K_{n+1}(x) - K_n(x) = [x_{n+1} <= x]. In particular K_n(x) is nondecreasing.
- G2 (successors increase): if x_n = x_m = x with n < m, then c(m+1) - c(n+1) = #{j in (n,m] : x_j <= x} >= 1.
- G3 (freeze): suppose x is visited at times n_1 < n_2 < ..., and between n_1 and n_k nothing strictly below x is
  visited (nothing equivalent to x either, in a preorder). Then c(n_i+1) = c(n_1+1) + i - 1. That is, the successors
  are consecutive indices.
- G4 (renewal => cofinite): if X is well-founded with finite down-sets and some element is visited infinitely often,
  take a minimal such element. Its successors are eventually K+1, K+2, ..., so every index > K occurs.

For the divisor lattice the converse also holds (REPORT 1.1: all values => infinitely many primes => 3 recurs). That
converse uses an infinite family of atoms whose strict down-sets carry the same frozen mass ({1}, mass 2). It fails in
general: in the chain every value occurs, but none recurs.

## 1. Catalogue [measured <= 1e7 unless stated; seed 1]

| variant | first terms | every value? | recurring value | class |
|---|---|---|---|---|
| eq: a(j) = a(n) | 1 1 2 1 3 1 4 1 5 | yes | 1 | trivial [proved] |
| le: chain (N, <=), e = id | 1 1 2 3 4 5 6 | yes (seed 1) | none | trivial [proved, 1.1] |
| ge: a(j) >= a(n) | 1 1 2 1 4 1 6 1 8 | NO: odd >= 3 never | 1 | trivial false [proved, 1.2] |
| mult: a(n) \| a(j) | same as ge | NO | 1 | trivial false [proved, 1.2] |
| mod m: a(j) = a(n) mod m | m=2: 1 1 2 1 3 4 2 3 5 6 | yes, each about m times | none | trivial [proved, 1.3] |
| cop: gcd = 1 | 1 1 2 2 2 2 | no (constant 2) | 2 | degenerate |
| pp: prime-power (or 1) divisors | ... 5 4 6 6 6 | no (fixed point 6 = 2+1+3) | 6 | degenerate |
| pdiv: prime divisors | 1 0 0 0 | no | 0 | degenerate |
| sq: a(j)^2 \| a(n) | 1 1 2 2 2 | no | 2 | degenerate |
| dist: distinct earlier values dividing | 1 1 1 1 | no | 1 | degenerate [proved, 1.4] |
| proper divisors only | 1 0 1 0 2 2 2 | no | 2 | degenerate |
| j < n instead of j <= n | 1 0 1 1 2 3 3 4 | = original, shifted | 3 | = original |
| K + count (divoff K) | K=1: original minus one leading 1 | = original with an extra seed | 3 or 4 | = original |
| div (original) | 1 1 2 3 3 4 4 5 | open | 3 | OPEN |
| sqf: squarefree, e = n-th squarefree | 1 1 2 3 3 4 3 5 7 | measured yes | 3 | original-like, open |
| gcd: gcd(a(j),a(n)) > 1 | 1 0 1 0 2 3 3 4 4 5 | measured yes | 3 (2.9% of terms) | original-like, open |
| bits: finite sets, e(c) = binary(c-1), inclusion | 1 1 2 3 3 4 6 4 7 | measured yes (mex 1.5e5 at 1e7) | 3, about log n times | original-like, open |
| tree: heap-ancestor order on N | 1 1 2 3 3 4 4 5 4 6 | measured yes, mex = max+1 | none | regular, section 7 |
| sm3: N^2 product order, e = 3-smooth in increasing order | 1 1 2 3 3 4 4 5 6 6 | unclear (mex 2.0e4, max 8.5e6) | none | chain-like |
| cantor: N^2 product order, e = Cantor diagonals | 1 1 2 3 3 4 4 5 6 5 | unclear (mex 2.0e4) | none | chain-like |
| sm5: N^3 (5-smooth) | 1 1 2 3 3 4 4 5 3 5 | unclear (mex 1.7e5) | none | chain-like |
| proj_S: g_S(a(j)) \| g_S(a(n)), g_S = S-smooth part | S={2}: 1 1 2 3 3 4 6 6 7 5 | YES for every finite S, and every S with sum 1/p < inf [proved, Thms 3.3, 3.5] | none (measured) | PROVABLE family |
| perm L / swap: chain, e permutes blocks | 1 1 2 1 4 5 6 6 | no (3, 8, 12, ... missing) | none | trivial false |
| proj_S, sum_{p in S} 1/p = inf (S = odd primes, primes > Y, primes = 1 mod 4) | | measured yes | none | zero-density renewal, open (3.6) |
| merge_Y: class (g_Y(m), Omega_{>Y}(m)) | | measured yes | none | chain-like, open (3.9) |
| Omega-world: Omega(a(j)) <= Omega(a(n)) | | measured yes | none | open; CF => slow freezing [Prop 3.10] |
| depth k: a(j) \| a(n), Omega(a(n)/a(j)) <= k | k=1: 1 1 2 3 3 4 2 4 4 5 | measured yes | 3 | original-like for k >= 1, open (6) |
| rad: rad(a(j)) \| rad(a(n)) | | measured yes | 3 | original-like, open |
| a(j) \| 2a(n) | 1 1 2 3 4 4 5 4 6 8 | measured yes | 4 | original-like, open |

Numbers at 1e7 (mex = least missing positive value; occ3 = occurrences of 3):
div mex 99,162, occ3 18,679. sqf mex 91,480, occ3 23,445. gcd mex 26,624, occ3 285,190, max 8.15e6.
bits mex 153,879, occ3 = 15, 17, 18, 19 at 1e5, 2e6, 5e6, 1e7. Atoms sit at indices 2^k+1, so "3 recurs" needs
infinitely many hits on that exponentially sparse set.
tree mex 6,145 = max+1. sm3 mex 20,391. cantor mex 20,479. sm5 mex 172,566.

**Down-set heuristic [conj]**: the behaviour is governed by the size of down-sets compared with the index.
- Chain-like regime: down-set of index c has size proportional to c (chain, N^2 with these enumerations, proj_S, where
  the classes have positive density). Counts grow linearly and nothing recurs.
- Divisor-like regime: down-set c^{o(1)} plus infinitely many atoms with equal frozen strict-down-set mass (divisors,
  squarefree, Boolean). There is a renewal value, and the problem is hard.
- tree: down-set log c but only two atoms. Regular, no renewal.

### 1.1 Chain [proved]
X = (N, <=), e = id, seed s.
- s = 1: a = 1, 1, 2, 3, 4, ..., i.e. a(n) = n for n >= 1. Induction: if a(0..n) = 1,1,2,...,n then all n+1 terms
  are <= n, so a(n+1) = n+1.
- s >= 2: a = s, 1, 1, 2, 3, ..., s, s+2, s+3, ..., i.e. a(1) = 1, a(n) = n-1 for 2 <= n <= s+1, and a(n) = n for
  n >= s+2. Exactly the value s+1 is missing; s and 1 occur twice.
- Proof for s >= 2: for 2 <= n <= s, the terms <= n-1 among a(0..n) are a(1..n) (n terms; a(0) = s > n-1), so
  a(n+1) = n. At n = s+1 every term is <= s, so a(s+2) = s+2. From then on, induction as for s = 1.
- Moral: "every element appears" depends on the seed in the chain. "Cofinitely many appear" is the robust notion.

### 1.2 Multiples and >= [proved]
For R = "a(n) | a(j)" and for R = ">=", seed 1:
- a(0) = a(1) = 1, a(2k) = 2k and a(2k+1) = 1 for k >= 1.
- Induction: among 1,1,2,1,4,...,1,2k, the only multiple of 2k (resp. the only term >= 2k) is a(2k) itself, so the
  count is 1. Then everything is a multiple of 1 (resp. >= 1), so the next count is 2k+2.
- Hence no odd number >= 3 ever appears.
- Reason: the up-set of a fresh maximum is just itself. Dual (up-set) counting collapses, so (d) of the programme is
  trivially false.

### 1.3 Finite quotients [proved]
If R is an equivalence relation with finitely many classes, every positive integer appears:
- some class C is visited infinitely often;
- the k-th visit to C outputs k (the counter of C counts exactly the visits to C);
- so every k appears.
(Example: mod m. Each value appears about m times.)

### 1.4 Distinct-count variant [proved]
c(n+1) = #{distinct values d among a(0..n) with d | a(n)} <= tau(a(n)). For any seed s: a(1) = 1, since the only
earlier value s divides s exactly once. Then a(n) = 1 for all n >= 1, since 1 has the single divisor 1.
Every variant whose count is bounded by a function f(a(n)) < a(n) collapses the same way.

## 2. Where the original sits

The proved and trivial cases above differ from the original in one of three ways:
(i) down-sets are large, so the sequence is pushed up linearly (chain, proj_S, N^2);
(ii) a finite quotient forces renewal;
(iii) the up-set or distinct-count structure collapses.
The original has small down-sets (tau) AND infinitely many atoms. The next section gives a family in which the
original's own machinery (REPORT 3.4, the CF world) can be pushed through to a proof, and shows exactly where it stops.

## 3. The proj_S family: a finite-dimensional model of the CF world

Let S be a finite set of primes, P = prod S, delta = delta(S) = phi(P)/P = prod_{p in S}(1-1/p). Let
g(x) = prod_{p in S} p^{v_p(x)} (the S-part), and

    a(0) = seed >= 1,   a(n+1) = #{ j <= n : g(a(j)) | g(a(n)) }.

"Classes" are the S-smooth numbers s. The counter is K_n(s) = #{j <= n : g(a(j)) | s}, and a(n+1) = K_n(g(a(n))).
As S grows to all primes, the relation tends pointwise to divisibility.

**Lemma 3.1** [proved]. The k-th term coprime to P (k = 1, 2, ...) is followed by k. Hence: every positive integer
appears <=> infinitely many terms are coprime to P.
Proof: if g(a(n)) = 1, then a(n+1) = K_n(1) = #{j <= n : a(j) coprime to P}. So the successors of the coprime terms
are 1, 2, 3, ... . Conversely, if every integer appears, then in particular the infinitely many integers coprime to P
appear.

**Theorem 3.2** [proved]. If delta(S) >= 1/2, then for every seed infinitely many terms are coprime to P, and every
positive integer appears. This covers S = {p} for every prime p (including 2, the borderline case), {3,5}, {3,7},
{3,7,11}, {5,7,11,13}, and all primes in (Q, Q^{2-eps}] for large Q.

Proof. Suppose no term after time T is coprime to P. For a class s, let
- h(s) = number of visits to s after T,
- Pi(s) = sum of h(s') over proper divisors s' of s,
- U(s) = h(s) + Pi(s).
Then h(1) = 0.

*Step 1 (density bound, as in REPORT 3.4(iv)): h(s) <= kappa·Pi(s) + P, where kappa = 1/delta - 1.*
- List the visits after T to classes dividing s as n_1 < n_2 < ... . By G1, K_{n_i}(s) = K_T(s) + i.
- If the i-th of these is a visit to s itself, then a(n_i + 1) = K_T(s) + i is a term after T, so it is not coprime
  to P.
- Hence every integer coprime to P in (K_T(s), K_T(s) + H'] (for H' up to the number of such visits) is
  K_T(s) + i for an i that is a visit to a proper subclass.
- An interval of length H' contains at least phi(P)·floor(H'/P) >= delta·H' - phi(P) integers coprime to P.
- So delta·H' - phi(P) <= Pi(s). First, if Pi(s) is finite then h(s) is finite. Second, with H' = h + Pi:
  h(s) <= (1/delta - 1)·Pi(s) + phi(P)/delta.
- By induction over the divisor order (h(1) = 0), every h(s) is finite.

*Step 2 (summability; needs delta > 1/2).* Let D be a finite divisor-closed set of classes, and zeta_S(1) = sum over
S-smooth s of 1/s = 1/delta. Then

    sum_{s in D} h(s)/s <= kappa · sum_{s' in D} h(s') · sum_{t > 1} 1/(s' t) + P·zeta_S(1)
                        =  kappa (1/delta - 1) · sum_{s' in D} h(s')/s' + P/delta.

Since kappa·(1/delta - 1) = (1/delta - 1)^2 < 1 exactly when delta > 1/2, we get
sum_s h(s)/s <= P / (delta(1 - kappa^2)) < inf. Then sum_s U(s)/s = zeta_S(1)·sum_s h(s)/s < inf, so U(s)/s -> 0
as s -> inf through S-smooth numbers.

*Step 3 (size; the self-embedding).* Let n > T and s = g(a(n)).
- Then a(n+1) = K_n(s) <= K_T(s) + U(s) <= T + 1 + U(s).
- Also g(a(n+1)) <= a(n+1). Hence g(a(n+1)) <= T + 1 + U(g(a(n))).
- Each class is visited only finitely often, and there are finitely many classes below any bound, so g(a(n)) -> inf.
- Choose X with U(s) <= s/3 and T+1 <= s/3 for all s >= X, and n_0 with g(a(n)) >= X for n >= n_0.
- Then g(a(n+1)) <= (2/3)·g(a(n)) for all n >= n_0, which is impossible.

*Borderline delta = 1/2.* This happens only for S = {2}: for odd primes, 2·prod(p-1) = prod p is impossible by
parity. Step 1 is replaced by the exact form of G3:
- After T all terms are even. Two consecutive visits to class 2^c with no visit to a class 2^{c'}, c' < c, in
  between have consecutive outputs (G3), and one of those outputs is odd: contradiction.
- So h(2^c) <= 1 + Pi(2^c). Induction gives h(2^c) <= 2^{c-1} and U(2^c) <= 2^c - 1.
- An output y from class 2^c satisfies 2^{v_2(y)} <= y <= T + 2^c. So v_2(y) <= c as soon as 2^c > T.
- Classes tend to infinity, so eventually the class index is nonincreasing, hence eventually constant. That
  contradicts the finiteness of h. QED.

**What the proof uses**:
(a) lattice-level facts G1-G3;
(b) one piece of arithmetic: integers coprime to P have density delta in every long interval (Jacobsthal / CRT);
(c) the self-embedding: the class of the integer y is at most y;
(d) two finiteness properties of the class lattice: zeta_S(1) < inf (finite dimension) and kappa·(zeta_S(1)-1) < 1.

**Where it breaks.** For the original, S is effectively all primes. There zeta(1) = inf, so (d) fails no matter how
small kappa is. This is the meta-verdict of REPORT 4.3 again, now localised:
- Step 2 is the only place that fails, and it fails for two independent reasons: infinite dimension, and
  delta <= 1/2.
- Inside the finite-dimensional family, the fixed-constraint argument works exactly up to delta = 1/2, i.e.
  kappa = 1. It fails for {2,q} and {3,5,7}: with only the fixed constraint "landing not coprime to P", the tower
  model wins (REPORT 4.1: P = 6 gives tower counts 3^a, beating the class sizes 2^a).
- That threshold is an artifact. Section 3.3 removes it by letting the forbidden set of landings grow with time.

**Data** [measured <= 1e7]: fraction of terms coprime to P, against delta:
S={2} .5126/.5; {3} .6689/.6667; {5} .7999/.8; {7} .8571/.8571; {2,3} .3399/.3333; {3,5} .5425/.5333;
{3,7} .5765/.5714; {5,7} .6893/.6857; {3,5,7} .4633/.4571; {2,3,5} .2722/.2667; primes <= 29 .1594/.1579.
Landings equidistribute modulo P in this world, slightly above delta. No value recurs: the maximum multiplicity is
6-15 at 1e7. The values form a linearly moving front (mex ~ delta·n). Theorem 3.2 is consistent with all of this.
`test_projB.py` checks the unconditional forms of G3, Step 1 and the counter identity: 0 violations in 1,162 (T,s)
tests for S = {2}, {2,3}, {3,5,7} at N = 3e4.

### 3.3 All finite S: bootstrapping the density bound

**Theorem 3.3** [proved; Lean for seed 1: ProjSMain.projS_all_appear, projS_classOne_recurs]. For EVERY finite set S of primes and every seed. For a finite initial history H instead of a seed, the same holds except that only the integers > #(class-1 elements of H) are guaranteed:
- in proj_S some class is visited infinitely often;
- infinitely many terms are coprime to P;
- every positive integer appears.
This supersedes Theorem 3.2. In particular proj_{2,3}, proj_{2,3,5}, ..., i.e. "divisibility as seen by the
primes <= Y", satisfies the conjecture for each fixed Y.

Proof.
(i) Reduction to renewal. If some class recurs, take a divisor-minimal recurring class s*. After its proper
subclasses stop, its successors are consecutive integers (G3). Infinitely many of them are coprime to P, so class 1
recurs, and Lemma 3.1 finishes the proof.

(ii) Setup. Suppose instead that every class is visited only finitely often. Fix a bound X. The classes s < X are
finitely many, so there is a time T_X after which no term has class < X.

(iii) Step 1' (bootstrapped density). Let A_X = {m >= 1 : g(m) < X}.
- For each S-smooth s0, the set {m : g(m) = s0} = {s0·u : gcd(u,P) = 1} has exactly phi(P) elements in every
  period of length s0·P.
- Hence every interval of length H contains at least d_X·H - n_X·phi(P) elements of A_X, where
  d_X = delta·sum_{s0 < X} 1/s0 and n_X = #{S-smooth s0 < X}.
- Because delta·zeta_S(1) = 1, we have d_X -> 1 as X -> inf.
- Repeat Step 1 with "coprime to P" replaced by "in A_X". Outputs after T_X are not in A_X, so every element of A_X
  that the counter of s passes after T_X is passed at a proper-subclass visit.
- Result: h_X(s) <= kappa_X·Pi_X(s) + C_X, with kappa_X = 1/d_X - 1 -> 0 and h_X, Pi_X counting visits after T_X.

(iv) Step 2. Choose X so large that kappa_X·(zeta_S(1) - 1) < 1. Then, exactly as before,
sum_s h_X(s)/s < inf, hence U_X(s)/s -> 0.

(v) Step 3. Unchanged, with T replaced by T_X: g(a(n+1)) <= T_X + 1 + U_X(g(a(n))) <= (2/3)·g(a(n)) eventually.
That is impossible. QED.

Numerical check of the counting statement of Step 1' (unconditional form, `test_projB2.py`):
- #(A_X in (K_T(s), K_T(s) + h + Pi]) <= Pi + #{s-visits after T whose output lies in A_X};
- the density lower bound for A_X in every interval.
Result: 0 violations in 928 (T,s) tests for S = {2,3} (X=50), {2,3,5} (X=200), {2} (X=64), N = 2e4.

### 3.4 The abstract criterion, and why divisibility fails it

The proof works verbatim for the scheme c(n+1) = #{j <= n : gamma(c(j)) <= gamma(c(n))}, where (Q, <=) is a
locally finite poset with finite down-sets and gamma : N -> Q is a "class map", under three conditions:
- (A) Tightness: for every eps > 0 there is a finite down-closed F in Q such that gamma^{-1}(F) has lower natural
  density >= 1 - eps. Initial segments suffice, because every counter interval in Step 1' starts below T_X + 1
  (see 3.5); uniformity over all intervals (periodicity) is not needed.
- (B) Summable up-sets: there is a weight w > 0 on Q such that sum_{x >= x'} w(x) <= Z·w(x') for all x', and
  {x : w(x) >= eta} is finite for every eta > 0.
- (C) Size: w(gamma(y)) >= 1/(C·y) for all y.
Conclusion: some class recurs; by G4 every large index occurs. For proj_S: w(s) = 1/s, Z = zeta_S(1), C = 1.

The divisor lattice (Q = (N,|), gamma = id) fails as follows:
- (A) fails completely. gamma is injective, so every finite F has density 0. In the original, "after T_X all
  landings are >= X" is no constraint at all, because the counters already live far above X.
- (B) and (C) fail together by a logarithm. (C) forces w(y) >= 1/(Cy), but sum over multiples
  sum_t w(x t) ~ w(x)·zeta(1) = inf.
- Every injective enumeration fails (A). This covers squarefree, bits, sm3, cantor and tree. So none of the
  chain-like or original-like rows of section 1 is reachable by this method, whatever its other properties.
- (B) and (C) alone already exclude injective maps:
  sum_x w(x)·#gamma^{-1}(x) = sum_y w(gamma(y)) >= sum_y 1/(Cy) = inf,
  while (B) at the bottom element gives sum_x w(x) < inf. So the fibres of gamma must be infinite on a set of
  w-mass enough to absorb the harmonic series. The method needs a genuine quotient: compression is not a side
  condition.

**Answer to "which property of divisibility makes the problem hard"** [interpretation]: the self-embedding
N -> (N,|) is injective and non-compressing. Each landing value is its own class, so the set of "small" classes has
density 0 among landing values. In every world where almost all integers have small class (tight gamma), the
elementary freeze + density + size argument proves the conjecture with no equidistribution input. In the
divisibility world, the analogous input would be a positive-density statement about landings in a fixed finite set
of values. That is exactly the landing-equidistribution problem of REPORT 4.7, which is how REPORT's sufficient
statements S11, L-dom, T* and S-form all end up.

**Where it breaks along proj_S -> original** (S = primes <= Y, Y -> inf):
- Each Y is proved, but nothing is uniform in Y. The freezing time T_X is ineffective.
- The required X satisfies 1 - d_X <~ 1/(zeta_S(1) - 1) ~ 1/(e^gamma log Y).
- So the scale at which "almost all landing integers have a frozen class" must hold goes to infinity with Y.
- The limit object (Y = inf) has d_X = 0 for every X.

### 3.5 Infinite S: the dividing line is sum_{p in S} 1/p

proj_S makes sense for any set S of primes; S = all primes is the original problem.

**Theorem 3.5** [proved]. If sum_{p in S} 1/p < inf, then proj_S satisfies the conjecture: some class recurs,
infinitely many terms are S-free, and every positive integer appears. This holds for every seed; for a finite initial history, all integers above its number of S-free elements appear.

Proof: the proof of 3.3, with three changes.
1. delta_S = prod_{p in S}(1-1/p) > 0, and zeta_S(1) = sum over S-smooth s of 1/s = 1/delta_S < inf (Euler product).
2. The set of S-free integers has natural density delta_S. Upper bound: truncate to the primes <= y. Lower bound: the
   integers <= Y divisible by some p in S with p > y number at most Y·sum_{p > y, p in S} 1/p.
   Hence A_X = union over s0 < X of s0·(S-free integers) has density d_X = delta_S·sum_{s0 < X} 1/s0 -> 1.
   Periodicity is lost: the Jacobsthal function of an infinite S is infinite. It is not needed:
   - in Step 1' the counter interval is (K_T(s), K_T(s) + H] with K_T(s) <= T_X + 1, a bounded start;
   - so #(A_X in that interval) >= d_X·H - (T_X + 1) - o(H), uniformly in s;
   - this gives h_X(s) <= (1/(d_X - eps) - 1)·Pi_X(s) + C_eps.
3. In step (i), the consecutive successors of a minimal recurring class contain infinitely many S-free integers,
   because their density delta_S is positive.
Steps 2 and 3 are unchanged. QED.

**Lemma 3.5a (explicit form of the interval count; referee version).** Let sum_{p in S} 1/p < inf and
delta = prod_{p in S}(1 - 1/p).
(a) For Z >= 1 and every y >= 2:
    |#{u <= Z : u S-free} - delta·Z| <= 2^{pi_S(y)} + Z·(sum_{p in S, p > y} 1/p) + Z·|prod_{p in S, p <= y}(1-1/p) - delta|,
    where pi_S(y) = #{p in S : p <= y}.
    Proof: inclusion-exclusion over the squarefree products of the primes of S up to y. Each of the 2^{pi_S(y)}
    terms has error <= 1. Removing the multiples of primes of S above y changes the count by at most
    Z·sum_{p>y} 1/p. Choosing y = y(Z) -> inf slowly, with 2^{pi_S(y)} <= sqrt Z, the error is eps_1(Z)·Z with
    eps_1(Z) -> 0.
(b) Let A_X = {m : g_S(m) < X} = disjoint union over S-smooth s0 < X of s0·{S-free}, and d_X = delta·sum_{s0<X} 1/s0.
    By (a) applied to Z = Y/s0, #(A_X ∩ [1, Y]) >= d_X·Y - eps_2(Y)·Y with eps_2(Y) -> 0, for each fixed X.
(c) Counter intervals. For every a in [0, A0] and every H >= 1,
        #(A_X ∩ (a, a+H]) >= #(A_X ∩ [1, a+H]) - a >= d_X·H - A0 - eps_2(a+H)·(A0+H).
    So, given eps > 0, there is H_0(eps, X, A0) with #(A_X ∩ (a, a+H]) >= (d_X - eps)·H for all H >= H_0 and
    all a <= A0.
In Step 1' take A0 = T_X + 1. Every counter interval after T_X is (K_T(s), K_T(s) + H] with K_T(s) <= T_X + 1. So for
every class s, either h(s) + Pi(s) < H_0 or (d_X - eps)(h + Pi) <= Pi. In both cases
h(s) <= (1/(d_X - eps) - 1)·Pi(s) + H_0. This is uniform in s; only the starting points are restricted, never the
interval lengths. This is why no periodicity (Jacobsthal) is needed.

For sum_{p in S} 1/p = inf both inputs fail at once. The S-free integers have density 0 (Mertens), so (A) fails, and
zeta_S(1) = inf, so (B) fails. Examples: primes = 1 mod 4, odd primes, primes > Y, all primes (the original).
**So within this family the provable/open boundary is exactly Euler's divergence sum 1/p = inf**
[proved for the "provable" side; the open side is open for this method only].

Measured at 2e6 (fraction of S-free terms, i.e. class-1 visits; delta_S for convergent S):
- convergent: S = {p_k : k a power of 2} = {2,3,7,19,53,...}: .2673 (delta ~ .265). S = {primes k^2+1}: .3653
  (delta ~ .363).
- divergent: primes = 1 mod 4: .2836. Primes = 3 mod 4: .1870. Primes > 100: .1122. Primes > 10: .0100.
  Odd primes: .00075 (class1 = 1503 visits). The divergent cases with many small primes in S look original-like: in
  the "odd" world (classes = odd parts, class 1 = powers of 2) the top multiplicities sit at values just below the
  class-1 count. Growth data: section 3.6.

### 3.6 Divergent S: renewal survives at zero density [measured <= 2e7]

Number of S-free terms (= class-1 visits = renewal events) at N = 1e6, 2e6, 1e7, 2e7, and the local exponent over
1e6 -> 2e7:

| S | class 1 = | 1e6 | 2e6 | 1e7 | 2e7 | exponent |
|---|---|---|---|---|---|---|
| primes = 1 mod 4 | no p = 1 mod 4 | 292,348 | 567,236 | 2,665,307 | 5,201,040 | 0.96 (fraction .292 -> .260) |
| primes > 30 | 30-smooth | 53,054 | 82,895 | 232,007 | 358,649 | 0.64 |
| primes > 10 | 7-smooth | 13,638 | 20,044 | 49,380 | 72,808 | 0.56 |
| primes > 3 | {2^a 3^b} | 3,710 | 5,294 | 12,179 | 17,628 | 0.52 |
| odd primes | {2^a} | 1,055 | 1,503 | 3,140 | 4,320 | 0.47 |
| all primes (original) | {1} | (renewal through atoms instead: m(3) = 3,441 at 1e6, 18,679 at 1e7 ~ N/(log N)^4) | | | | |

- When class 1 is polylogarithmically thin (Y-smooth numbers), landings still hit it about N^{1/2} times. The renewal
  value is not fixed: a fresh atom q (class q, strict down-set = class 1) outputs K(1)+1. In the "odd" world the
  maximal multiplicities sit exactly at values ~ K(1), e.g. 1730 occurrences of 3748 at 2e7 with K(1) = 4320.
- The original is the extreme member. Its class 1 is {1} (frozen after two terms), and renewal runs through the atoms
  (primes, fixed output 3). It has the densest renewal of the divergent family.

## 4. Enumerations of N^2 and of the Boolean lattice (programme 2(b))

- Tight class maps give provable cases (section 3.4), e.g. N^2 with gamma(m) = (v_p(m), v_q(m)) (= proj_{p,q}), or
  the Boolean lattice of subsets of a finite or sum-1/p-convergent S with gamma(m) = {p in S : p | m}. There every
  element appears, for every seed.
- Injective enumerations: open, and none is reachable by the method.
  - sm3 (N^2 by size of 2^a 3^b) and cantor (diagonals) at 1e7: 4.23e6 distinct indices out of max 8.46e6. The holes
    are sporadic interior points (cantor (177,24), (45,237), ...), filled slowly: index 7397 is first seen at
    n = 5.1e6. mex ~ 2e4 grows (1.1e4, 1.5e4, 2.0e4 at 2e6, 5e6, 1e7), and no element recurs (max multiplicity 27).
    [conj] every element appears, at zero density.
  - bits (Boolean, binary enumeration) is original-like: atoms at 2^k+1, occ(3) ~ log2(mex).
- Non-tight non-injective maps: rad (support inclusion: a(j) R a(n) iff rad(a(j)) | rad(a(n))) is original-like, with
  renewal 3 (10,490 at 2e6). "a(j) | 2a(n)" is original-like with renewal value 4.

## 5. Fake worlds (programme step 4)

Goal: a provably FALSE instance of the scheme that shares the lattice-level structure.
- Provably false instances found: only the collapses: up-set counting (ge, multiples, 1.2), permuted chains (perm,
  swap), and the fixed points (pp, cop, sq, proper, dist).
- Reversing the order inside a tight world does not give one either. In "v_2(a(j)) >= v_2(a(n))" one proves
  a(2m) = 2m and a(2m+1) = oddpart(m), so every odd number recurs infinitely often: true, trivially.
- Every non-tight world simulated (sections 1, 3.6, 4) shows renewal at zero density.
- By section 3, a fake world must violate tightness (A): every tight world with (B), (C) is provably true. So the
  arithmetic input a fake world must lack is exactly "landings in a fixed finite set of classes have positive
  density". In divisor-like worlds that input is Euler's divergence of sum 1/p.
[status] No non-degenerate provably false world is known. This is consistent with REPORT 4: the word models there are
fake worlds at the level of inequalities, but none has been realised by an actual scheme.

## 6. Depth-restricted divisibility: the break is immediate

R_k: a(j) R_k a(n) iff a(j) | a(n) and Omega(a(n)/a(j)) <= k. This is reflexive; it is not transitive for k finite.
- k = 0 is the eq world (trivial, renewal at 1). k = inf is the original.
- The counter of y sums occ over the "ball" {y/d : Omega(d) <= k}. Unit steps and increasing successors still hold.
- A prime q has ball {q, 1}, so the k-th visit to q outputs 2+k. Hence the original's equivalences survive for every
  k >= 1: every value appears <=> 3 recurs <=> infinitely many primes are visited. Proof as REPORT 2.4 and G4, taking
  a recurring value with minimal Omega.
[measured] (2e6; k=1 also at 1e7):

| k | occ(3) at 1e5 / 1e6 / 2e6 | mex at 2e6 | max at 2e6 | most frequent |
|---|---|---|---|---|
| 1 | 147 / 398 / 560 (1,165 at 1e7) | 3,734 | 4,280 | values near the front: 1306 (1030x); 2901 (2292x) at 1e7 |
| 2 | 295 / 884 / 1,261 | 8,691 | 11,878 | 3 |
| 3 | 473 / 1,748 / 2,591 | 18,090 | 31,286 | 3 |
| 4 | 606 / 2,550 / 3,928 | 21,212 | 54,115 | 3 |
| 6 | 674 / 3,295 / 5,354 | 25,569 | 95,048 | 3 |
| inf (original) | 688 / 3,441 / 5,730 | 27,344 | 112,895 | 3 |

- Already at k = 1 the renewal (3) has zero density (~ n^{0.43}), and the problem has the original's form: landings
  must hit primes, with no Jacobsthal bound (prime gaps are unbounded).
- So in the depth direction the break is between k = 0 and k = 1: nothing is gained by thinning the counter. The k = 1
  world, a(n+1) = occ(a(n)) + sum_{p | a(n)} occ(a(n)/p), is the simplest open member [conj true].

### 3.7 Why the bootstrap does not reach divergent S (quantitative) [analysis]

Let S have prime density theta in the Mertens sense: sum_{p in S, p <= x} 1/p = theta·log log x + O(1). Example:
primes = 1 mod 4, theta = 1/2.
- The S-free integers <= Y number about Y (log Y)^{-theta}.
- For random m <= Y, log g_S(m) / log Y tends to a Beta(theta, 1-theta) law. So A_X = {m : g_S(m) < X} has
  density d(lambda) ~ c·lambda^{-theta} in [1, X^lambda], and d tends to 0 slowly instead of tending to 1.
- Step 1' then gives h(s) <= kappa(s)·Pi(s) + C with kappa(s) ~ (log U(s) / log X)^theta, a factor that grows with
  the scale of the counter.
- Feeding this into the tower recursion: U(p^a) <= prod (1 + kappa) ~ exp(theta·a·log a). This beats the class size
  p^a, so pure towers can escape and Step 3 fails.
This is the meta-verdict of REPORT 4.3 again: once the forbidden landing set has density -> 0, no inequality-only
argument controls the towers.
[measured] Landings still follow the S-free density: for primes = 1 mod 4 the class-1 fraction is .292, .284, .2665,
.260 at 1e6, 2e6, 1e7, 2e7, against (log n)^{-1/2} = .269, .263, .249, .244. The ratio is 1.087, 1.080, 1.070,
1.066: slowly decreasing, consistent with c·(log n)^{-1/2}·(1 + O(1/log n)).
So all divergent-S worlds sit on the same side as the original: proving them needs landing equidistribution w.r.t.
a density-zero target set.

## 7. Tree world (heap-ancestor order) [measured; partial theory]

x <= y iff x = floor(y / 2^k) for some k >= 0. Seed 1: 1 1 2 3 3 4 4 5 4 6 5 5 6 6 7 5 7 6 8 7 7 8 8 9 ...
- [proved, general] In any scheme with finite down-sets the sequence is unbounded: if it were bounded, some value
  would recur; a minimal recurring value has eventually consecutive successors (G3), contradicting boundedness.
- [measured <= 2e6] Every new maximum equals the previous maximum + 1. So the set of values is always an initial
  segment [1, M_n], and with unboundedness every value appears.
- [measured <= 3e5, every 997th step] Invariant I1: for every value y, count_n(y) = sum_k occ_n(y >> k) <= M_n + 1.
  I1 implies the previous item. A proof of I1 needs the self-similar block structure: phases in which a fixed u
  alternates with a running w; the first value of a new dyadic block, e.g. 65, alternates with 49..64 (see
  `tree3.py`).
- [measured] M_n ~ 2 sqrt(n) (3072 at 2e6, 6144 at 1e7). occ(2^k) = 3·2^{k-2} once frozen. No value recurs.
- Role in the landscape: small down-sets (log) but only two atoms (2, 3). Every value appears with NO renewal, so the
  equivalence "every value appears <=> some value recurs" (REPORT 1.1 (a) <=> (c)) needs infinitely many atoms with
  frozen equal strict-down mass.

### 3.8 Landing statistics in tight worlds are positive but biased [measured <= 1e8]

The fraction of class-1 terms has a limit that is NOT delta(S):
- S={2}: .512558, .5125976, .5126474 at 1e6, 1e7, 1e8, so -> .51265 against delta = .5.
- S={3}: .668850, .668917, .668937, so -> .66894 against delta = .66667.
Class frequencies in proj_{2} at 1e8 (f_c = share of terms with v_2 = c): .51265, .25348, .11721, .05795, .02942,
.01464, .00733, ... From c = 4 on, f_c is about f_{c-1}/2.
Transition law P(class of next | class of current) (`proj2stat.c`):
- From class 0 it is exactly the ruler law 1/2, 1/4, 1/8, ... . This is forced: the k-th odd term outputs k.
- From classes 1, 2, 3 the next term is odd with probability .5000, .5961, .5251. The excess comes from the
  low-class counters, whose parities are correlated with the visit pattern.
- From class >= 4 the law is ruler again, to within 1%.
So even in the provable worlds, landings are not equidistributed modulo P. The proof of section 3 needs only
positivity, which tightness supplies. An exact computation of .51265 looks feasible (a finite-state analysis of the
counters of classes <= 3); not attempted.

### 3.9 merge_Y: large primes merged into one letter [measured <= 2e7]

class(m) = (g_Y(m), Omega_{>Y}(m)), with order (s,k) <= (s',k') iff s | s' and k <= k' (`merge.c`). This sits
between proj_Y (large primes invisible) and the original (large primes distinct).
- Class (1,1) is the set of primes > Y. Its k-th visit outputs k+2, so: every integer appears <=> primes > Y are
  landed on infinitely often. These are the original's renewal targets, but here any large prime counts, not only
  new ones.
- (B) and (C) hold, with w(s,k) = 1/(s·Y^k). Tightness (A) fails only through the Poisson(log log x) drift of
  Omega_{>Y}, which still gives density 0.
- Running the bootstrap gives kappa ~ log H (primes have density 1/log H in the counter range). Then the k-towers
  escape: U(1,k) ~ (k log k)^k > Y^k. So the method fails again.
Data: large-prime landings / n = .0875, .0826, .0769, .0731, .0697 at 1e6, 2e6, 5e6, 1e7, 2e7 (Y=2). Y = 3, 10, 100
give almost the same: .0703, .0711, .0767 at 2e7. This is close to 1/log(max) (1/log 2e7 = .0595; ratio about 1.2).
The world is chain-like: linear frontier, max ~ n. So in merge_Y, landings hit the primes at the prime density of
their scale. The original hits NEW primes about N/(log N)^4 times; there the values live at n^{0.86} and a landing
must find an unseen prime.

### 6.1 Renewal law along the depth family [measured <= 1e8]

occ(3) at 1e5 / 1e6 / 1e7 / 1e8, with the local exponent per decade, log10 of the ratio:

| k | occ(3) | exponents | N/occ(3) at 1e8 | mex / max at 1e8 |
|---|---|---|---|---|
| 1 | 147 / 398 / 1,165 / 3,205 | .433 .466 .440 | 31,201 | 29,085 / 29,624 |
| 2 | 295 / 884 / 2,742 / 8,247 | .477 .492 .478 | 12,126 | 75,534 / 93,964 |
| 4 | 606 / 2,550 / 10,985 / 49,221 | .624 .634 .651 | 2,032 | 417,677 / 911,471 |
| 8 | 691 / 3,432 / 18,290 / 104,224 | .696 .727 .756 | 960 | 669,213 / 3,007,055 |
| inf (original) | 688 / 3,441 / 18,679 / 107,925 | .699 .735 .762 | 927 | 640,038 / 3,175,830 |

- For k <= 2 the renewal looks like a genuine power law with a stable exponent < 1/2.
- For k >= 4 the local exponent increases, consistent with the original's N/(log N)^4 (exponent -> 1).
- Depth 8 is already numerically almost the original: few landings have more than 8 prime factors beyond a
  divisor.
So the finer the counter, the denser the renewal. The original sits at the dense end of the family, but all members
renew at zero density.

### 3.10 The Omega-world: non-tightness reduces exactly to effective freezing

Omega-world: a(n+1) = #{j <= n : Omega(a(j)) <= Omega(a(n))}. The classes form a chain k = Omega. This is merge_1 of
3.9. It is the simplest non-tight world:
- (B) and (C) hold, with w(k) = 2^{-k} and 2^{Omega(y)} <= y;
- tightness fails only by the log log n drift of Omega.
Facts:
- [proved] Class 0 = {1} occurs twice. The i-th prime term is followed by 2+i. A minimal recurring class has
  eventually consecutive successors, which contain primes. Hence: every integer >= 2 appears <=> infinitely many
  prime terms <=> some class recurs.
- [measured <= 2e7] Prime terms are .1157 of terms at 6e4 and .0705 at 2e7. Linear frontier (max ~ n).

**Proposition 3.10** [proved]. Suppose only finitely many terms are prime (CF). For X >= 2 let T_X be the last time n
with Omega(a(n)) < X; it is finite, since every class is visited finitely often. Then
log(T_X + 1) >= c·(9/4)^X - C for absolute constants c, C > 0.
In words: classes below X must keep being visited until time exp(c·2.25^X). Freezing can be at most doubly
exponentially fast, matching the typical size Omega ~ log log n.

Proof.
1. Setup. Let T = T_X, and for k >= X-1 let U(k) = #{n > T : Omega(a(n)) <= k}, so U(X-1) = 0.
2. Sweep. By G1, as n runs through the times > T with Omega(a(n)) <= k, the counter K_n(k) takes each value in
   (K_T(k), K_T(k) + U(k)] exactly once, and K_T(k) <= T+1. If Omega(a(n)) = k, then a(n+1) = K_n(k) is a term after
   T, so Omega(a(n+1)) >= X. Hence every m in that interval with Omega(m) < X is swept at a visit to a class in
   [X, k-1]:
       U(k) - N_X(T+1+U(k)) <= U(k-1),   N_X(Z) := #{m <= Z : Omega(m) >= X}.
3. Count. By the bound sum_{m<=Z} (3/2)^{Omega(m)} <= C_0 Z (log Z)^{1/2} (Selberg-Delange, any t < 2),
   N_X(Z) <= C_0 Z (log Z)^{1/2} (2/3)^X. This is <= Z/4 whenever log Z <= c_1 (9/4)^X ("tight scale").
4. Growth. The sweep inequality also holds for every initial segment: H - N_X(T+1+H) <= U(k-1) for all H <= U(k).
   Let u_k = (T+1)((4/3)^{k-X+1} - 1), which satisfies u_k = (4/3)u_{k-1} + (T+1)/3 and u_{X-1} = 0. Inductively,
   if U(k) > u_k, take H = floor(u_k) + 1. At a tight scale this gives H <= (4/3)U(k-1) + (T+1)/3 <= u_k, a
   contradiction. Hence U(k) <= u_k <= (T+1)(4/3)^{k-X+1}.
5. Size. For n > T with Omega(a(n)) = k, a(n+1) <= T+1+U(k) <= 2(T+1)(4/3)^{k-X+1}. So, with d_n = Omega(a(n)) - X
   and Delta = 1 + log2(T+1) - X:
       d_{n+1} <= Delta + 0.415·(d_n + 1).
   Since d_{T+1} <= Delta, induction gives d_n <= 2.5(Delta + 1) for all n > T.
6. Contradiction. All classes after T lie in the finite set [X, X + 2.5(Delta+1)]. But each class is visited only
   finitely often, and there are infinitely many visits.
7. Validity. Steps 4-5 are needed only for k <= X + 2.5(Delta+1). There Z <= 2(T+1)(4/3)^{2.5(Delta+1)+1}
   <= C'(T+1)^{2.04}, so the tight-scale condition holds unless log(T+1) >= c(9/4)^X - C. QED.
(With t -> 1+ instead of 3/2, the base 9/4 improves to any number < e.)

Numerical check (`test_omega.py`): the unconditional sweep inequality of step 2, with the lower visits of all
classes and the class-k visits landing below X counted on the right, holds in 225/225 (T, X, k) tests at N = 6e4.

**Meaning.** In the Omega-world the proj_S argument closes if the freezing time is effective (doubly exponential).
The only missing input is an effective rate at which small classes stop being visited, i.e. an effective version of
"the frontier advances". For the original this is REPORT open problem 6 (quantitative early barrier). The
Omega-world may be the cleanest place to attack it: one-dimensional class chain, explicit typical class size
log log n, renewal through primes as in the original.

## 8. Referee report on 04 §27/§28 (candidate proof of the original), and the cross-world check

Referee: notes/05 (independent; I read §23.1-23.3, §27 and §28 from the definitions).
**Verdict: CORRECT.** I found no gap. Line-by-line checks follow.

### 8.1 Checks
- **Theorem E (§27 STEP 1 / 28 L3).**
  - Let B = {1 <= n <= N-1 : F(n+1) > N^{0.85}}; its complement in [1, N-1] has < N/4 elements when (I) fails.
  - For n in B, F(n+1) = sum_{d | F(n)} occ_n(d) > N^{0.85} with tau(F(n)) <= N^{0.01}. So some d | F(n) has
    occ_N(d) >= occ_n(d) > N^{0.84}.
  - Heavy set: |Hv| <= (N+1)/N^{0.84}. Not (II) means d >= N^{0.7}, so F(n) = dk with k <= N^{0.3} and
    |H'| <= 4N^{0.46}.
  - For n with n, n+1 in B (>= N/2 - 3 of them) both coordinates of (F(n), F(n+1)) lie in H'.
  - F3 (from G2: equal terms have strictly increasing successors) makes the pairs distinct:
    N/2 - 3 <= 16 N^{0.92}. False. OK.
- **Density lemma (23.2 / L5).**
  - If Omega(m) >= K, the product d of the j smallest prime factors satisfies d^{1/j} <= m^{1/Omega(m)}
    (geometric means), so d <= m^{j/K}. OK.
  - Rankin needs z < 2 because of p = 2 (z = 1.9 or 3/2): fine.
  - The +1 per divisor is absorbed because |I| >= E >> D. OK.
- **Window inequality (23.3 Step 1 / L6).** This is my Step 1' with Phi in place of A_X.
  - J_v = (c_T(v), c_N(v)] subset [1, N+1].
  - Its length is h(v) + P(v), because 1 does not occur after time 1.
  - Each y in J_v is c_t(v) for exactly one t in (T, N] with F(t) | v. If F(t) = v, then y = F(t+1) with
    t+1 <= N+1. Hence #(Phi ∩ J_v) <= P(v) + x(v).
  - sum_v x(v) <= X_N + 1: the times t+1 are distinct and lie in (T+1, N+1]; the +1 is for N+1. OK.
  - Exceptions enter additively, only through x(v) and the short-window term E: h <= kappa P + E + 2x. OK.
- **L7 (weighted sum).** sum_v (1/v) sum_{e | v, 1<e<v} h(e) = sum_e (h(e)/e) sum_{t >= 2, et <= W} 1/t
  <= (log W) S. The recursion is used for every v in [2, W], with h = 0 for non-values. This is exactly where my
  §3 needed zeta_S(1) < inf. Here the up-set harmonic sum is only log W, and it is beaten by kappa = o(1/log N).
  The divergence of sum 1/t is harmless because kappa -> 0 at a rate (log N)^{-1.3} (or exp(-c(log N)^{1/5}) in
  §28). OK.
- **L8 (Theorem F).** Under X_N < N^{0.1}: S <= 2(E(1+log(N+1)) + 2(X_N+1)) ~ 4N^{0.1}.
  - h(v) <= vS gives #{n <= N : F n <= N^{0.85}} <= N^{0.8} + 1 + N^{0.85}·S ~ 4N^{0.95} < N/4.
  - occ_N(d) <= N^{0.8} + 1 + d·S <= 5N^{0.8} < N^{0.84} for d < N^{0.7}.
  - Both alternatives of E fail. OK.
- **Theorem A (STEP 4).** Under CF:
  - the minimal values M are finite (3.1);
  - every value >= 2 is divisible by a minimal value (06 Lemma 1.0), hence shares a prime with P;
  - between two maximal runs of consecutive successors of v there is an occurrence of a proper divisor > 1 (1 never
    occurs after time 1), and a run of j(P) consecutive integers contains one coprime to P;
  - so m(v) <= J(1 + P(v)) for ALL v and all time. Unfolding gives m(v) <= sum_t J^t f_t(v) <= W(JW)^W with
    W = Omega(v). Lean-checked (TheoremA). OK.
- **Closing (STEP 5 / L9).**
  - Low-Omega terms (Omega < K) have successor <= 2 + 2^K·max_{d|x} m(d) <= V with log V = O(K log K).
  - Theorem F gives >= N^{0.1} such successors, at distinct times <= N+1.
  - The total number of occurrences, ever, of values <= V is <= V·max_{Omega(v) <= log2 V} h_J(v) = N^{o(1)}.
  - N_0 depends on J only. OK.
- Numerically, L6 holds with 0 violations in four other worlds as well (`compute/variants/test_L6_worlds.py`,
  N = 6000: depth-1 576 tests, squarefree 1200, a(j)|2a(n) 1200, tree 294). This is an identity-level check.

### 8.2 Cross-world consistency
The chain uses:
- (R1) successor = occurrence sum over a down-set that is small (<= N^{delta}) and "divisor-like": a heavy
  element u below x determines x up to a cofactor <= N/u. This makes H' small in Theorem E.
- (R2/R3) reflexive counting, which gives unit steps and pair injectivity.
- (R4) a height (Omega) whose low set Phi has density 1 - o(1/log N) in short intervals.
- (L7) up-set harmonic sums <= log W.
- (R5) Theorem A: finitely many minimal elements plus a Jacobsthal-type run bound under the negation.

| world | R1 | R2/3 | R4 | R5 | conclusion true? | verdict |
|---|---|---|---|---|---|---|
| original | yes | yes | yes | yes | ? | proved by the chain |
| depth-k (k >= 1) | yes (ball of divisors) | yes (G2 holds for non-transitive balls) | yes | yes: ball-minimal values, every value has a ball-descending chain to one; runs of consecutive successors are values | measured yes | chain applies; consistent |
| squarefree enumeration | yes (index form) | yes | yes | FAILS as stated: runs of consecutive SQUAREFREE numbers all sharing a factor with P are unbounded (CRT). Inside [1, N+1] the provable bound is only a power of N (gaps between squarefree numbers coprime to P; conjecturally O(log N)). With J = N^c the bound V = N^{cK} is too big | measured yes | chain does NOT apply verbatim. It would apply with J(N) = N^{o(1/K)}, which is a squarefree-gap conjecture. Consistent (no false proof) |
| a(j) \| 2a(n) | yes (divisors of 2a(n)) | yes | yes | plausible, confinement to be re-derived (cf. shift rules, 04 §28.2) | measured yes | open whether verbatim |
| rad-inclusion | NO: the down-set {u <= N : rad u \| rad v} can have size N^{c} for primorial-like v | yes | yes | ? | measured yes | not verbatim |
| bits (Boolean, binary) | partly: 2^{popcount} can reach N | yes | analogue via popcount | Jacobsthal analogue holds (bounded runs avoiding a finite bit set) | measured yes | needs a patch of E for high popcount; consistent |
| tree (heap ancestors) | yes (log-size down-sets) | yes | (vacuous) | **NO**: every integer >= 2 descends from 2 or 3, so there is no confinement and runs are unbounded. Indeed occ(2^k) = 3·2^{k-2} | the chain's conclusion "some value recurs" is FALSE here | **the key negative test: R5 is what fails, and is indispensable** |
| eq | yes | yes | yes | yes | true | consistent |
| chain, perm/swap, mod m, ge, mult | NO (down-set ~ v, or infinite up-sets/classes) | yes | | | mixed (ge, mult, perm false) | consistent: R1 fails exactly where false |
| pp, cop, sq, proper, pdiv, dist (fixed points) | | NO: non-reflexive counts, pair injectivity fails (6,6,6,...) | | | false | consistent: Theorem E's F3 fails |
| gcd > 1 | NO (infinite dense down-set) | yes | | | measured yes | not applicable |
| proj_S (any S), odd world, merge_Y, Omega-world | NO in element form (infinite classes). In class form Theorem E (II) holds trivially: classes are few and heavy | yes | | | true (Thm 3.3/3.5) / measured | not applicable; complementary to §3 |

Conclusions:
- No world satisfies all hypotheses while the conclusion is false. The tree is the sharpest test: it satisfies
  R1-R3, and there "some value recurs" really is false; the chain stops exactly at R5. So the arithmetic input of the
  proof is precisely Theorem A (confinement + Jacobsthal); Theorem F is lattice-plus-Omega and unconditional.
- The Omega-world (my direction (a)) is NOT settled. Its down-sets are infinite classes, so Theorem E's pair count
  says nothing (a heavy class does not determine the term). E/F and my bootstrap are complementary:
  - the bootstrap needs COMPRESSION (tight class map: most integers in a finite set of classes);
  - E/F needs INJECTIVITY with divisor-like small down-sets (few elements of each size below a heavy one).
  Worlds in between (Omega-world, odd world, merge_Y, divergent proj_S) have neither, and remain open.

### 8.3 General theorem (class-map language), as I would state it
Scheme c(n+1) = #{j <= n : e(c(j)) <= e(c(n))} on a poset Q with enumeration e : N -> Q. Suppose:
(i) <= is reflexive;
(ii) for c <= N+1, |down(e(c))| <= N^{o(1)}, and for u in Q, #{c <= N : u <= e(c)} <= N/|u| + O(1) for a size
     function |.| with |u| <= c whenever u <= e(c);
(iii) a height function Omega on Q with |down(x)| <= 2^{Omega(x)}, and #{c in I : Omega(e(c)) >= K} <= eta|I| for every
     index interval I subset [1, N+1] with |I| >= N^{0.01}, K = o((log N)^{1/4}), eta log N -> 0;
(iv) sum_{u >= x, |u| <= W} 1/|u| <= (1/|x|)(1 + log W);
(v) under "no element recurs": finitely many minimal elements, and a bound J (at most N^{o(1/K)} inside [1, N+1])
     on runs of consecutive indices all lying above a minimal element.
Then some element of Q recurs, and by G4 every large index occurs.
- The original satisfies (i)-(v) with |u| = u.
- depth-k satisfies (i)-(v).
- bits satisfies them, with a patch for high-height terms. Squarefree satisfies (v) only conditionally (short gaps
  between squarefree numbers coprime to P).
- The tree fails (v) only, and its conclusion is false.
- Tight worlds fail (ii); they are covered by §3 instead.

## 9. The seed 1^k: exact odometer phase (from 02 §10)

Original rule F(n+1) = #{j <= n : F(j) | F(n)} with seed F(0) = ... = F(k-1) = 1 (k ones), k >= 3.

**Theorem O** [proved; verified exactly for k = 3..120 by `compute/variants/onek_verify.py`].
(1) Phase 0: F(k) = k.
(2) Phase 1 (odometer on the window W = (k, 2k]): for u = k+1, ..., 2k the sequence runs the block
        B_u = u, (u, u+1), (u, u+2), ..., (u, 2k)        (length 1 + 2(2k-u)),
    the blocks following each other in order of u. Phase 1 occupies times k+1, ..., k^2+k (total length
    sum_u (1 + 2(2k-u)) = k^2).
(3) Exit: F(k^2+k+1) = 2k+1, the first value > 2k. At that moment occ(1) = k, occ(k) = 1, occ(v) = k for every
    v in (k, 2k], and every other occurrence count is 0.
(4) Phase 2a: for i = 1, ..., k the pair (2k+1, k+i) follows, i.e. F(k^2+k+2i-1) = 2k+1 and F(k^2+k+2i) = k+i,
    except that the last pair is just (k+k) after 2k+1 (so 2k terms in all). Then come 2k+2, 2k+2, 2k+3, ending at
    time k^2+3k+3. At the end of phase 2a: occ(v) = k+1 on (k, 2k], occ(2k+1) = k, occ(2k+2) = 2, occ(2k+3) = 1.

Proof.
- **Divisor structure.** In this range the values lie in {1, k} ∪ (k, 2k] ∪ {2k+1, 2k+2, 2k+3}.
  - For x in (k, 2k], every divisor 1 < d < x satisfies d <= x/2 <= k, and d = k occurs only for x = 2k. Since
    2 <= d < k are not values, c(x) = k + occ(x) + [x = 2k]·occ(k).
  - c(k) = k + occ(k), because the proper divisors of k other than 1 are < k and are not values.
  - c(2k+1) = k + occ(2k+1): a proper divisor of 2k+1 is <= (2k+1)/3 < k for k >= 3, and k does not divide 2k+1.
  - Similarly, c(2k+3) = k + occ(2k+3).
  - c(2k+2) = k + occ(k+1) + occ(2k+2): the divisor (2k+2)/2 = k+1 lies in W, and k does not divide 2k+2 for
    k >= 3.
- **Invariant for phase 1.** Just before block B_u: occ(v) = k for v in (k, u), and occ(v) = u-k-1 for v in [u, 2k].
  Each earlier block B_{u'} contains every w in (u', 2k] exactly once and u' itself 2k-u'+1 times, so for v < u:
  (v-k-1) + (2k-v+1) = k.
- **Inside B_u (u < 2k):**
  - After the opening u, occ(u) = u-k, so c(u) = u.
  - After the i-th repetition of u, occ(u) = u-k+i, so the next term is u+i.
  - The first visit in this block to u+i < 2k raises occ(u+i) to u-k, so c(u+i) = u and the next term is u.
  - At w = 2k: occ(2k) becomes u-k and c(2k) = k + 1 + (u-k) = u+1, which opens B_{u+1}.
- **Last block, B_{2k} = (2k).** occ(2k) becomes k and c(2k) = 2k+1. This is the exit. The phase starts because
  c(k) = k+1 at its first visit.
- **Phase 2a.** The i-th visit to 2k+1 outputs k+i. Each k+i < 2k then has occ = k+1, so c(k+i) = 2k+1. At k+i = 2k:
  c(2k) = k + 1 + (k+1) = 2k+2. Then c(2k+2) = k + (k+1) + 1 = 2k+2, next c(2k+2) = 2k+3. QED.

**Remarks.**
- This is the original's prime mechanism running alone. W is a divisibility antichain apart from k | 2k, so each
  v in W acts as an odometer digit: its i-th visit outputs k+i plus a frozen offset. The renewal value is k+1 (the
  "3" of this seed): every odd x in (2k, 3k) has no value divisor except 1 (a proper divisor is < k, and x/2 is not
  an integer), so its first visit outputs k+1.
- **First primitive value after the exit:** 2k+1 itself, at the exit time, and then 2k+3 at time k^2+3k+3.
- **Antichain windows in general [proved, same argument].** Suppose the current values lie in {1} ∪ A, where A is
  an antichain for divisibility containing none of the divisors of its own elements (other than 1), and occ(1) = r.
  Then F(n+1) = r + occ(F(n)) as long as outputs stay in A. This is a pure odometer, and the first output outside A
  ends it. (k,2k] with the single exception k | 2k is the maximal interval case.

**Later phases [measured, `compute/variants/onek2.c`, k = 10..200].** Times at which the first value exceeds m·k:
- m = 2: exactly k^2+k+1 (Theorem O).
- m = 3: about k^2 + c·k log k. The excess over the exit time is 256, 365, 934, 1938 for k = 40, 50, 100, 200,
  i.e. ~1.8 k log k.
- m = 4: 1.50, 1.28, 1.16 times k^2 for k = 40, 100, 200.
- m = 8: about 3.0-3.5 k^2, irregular in k.
After phase 2a the dynamics on (2k, 3k] is the HEAP-TREE world of §7 grafted onto W: the only value divisors of
x = 2k+j (j < k) are 1, the odd/even parent x/2 = k + j/2 in W (j even), and x itself. Even x get offset
k + occ(k+j/2) ~ 2k+1; odd x get offset k (primitive). The timing is no longer a polynomial in k; it depends on
small-prime arithmetic of k (x/3 enters once j > k). So a clean multi-phase exact solution does not exist beyond
phase 2a in this form.
- Renormalisation: after phase 2a the state is "flat" on W (occupation k+1) but split by parity on the next window:
  odd x behave like seed 1^k, even x like seed 1^{2k+1}. So the next scale is a two-type system, not a single 1^{k'}.
- A statement of the requested type, "f(k) -> inf primitive values for seed 1^k", holds trivially from phase 1
  (all v in (k, 2k) are minimal values: f(k) >= k-1). That is about different sequences, so it is not a step towards
  infinitely many primitives in one sequence.

### 3.11 Generic-landing law on the divergent side [measured <= 1e7]

For proj_S with divergent S, compare the actual number R(N) of S-free terms (renewals) with the prediction
pred(N) = sum_{n <= N} D(a(n)), where D(y) is the local density of S-free integers in [y/2, 3y/2]
(`compute/variants/proj_pred.c`). Ratio R/pred at N = 1e5, 1e6, 1e7:

| S | class 1 | ratio |
|---|---|---|
| primes = 1 mod 4 | no factor = 1 mod 4 | .990 .997 .997 |
| primes = 3 mod 4 | no factor = 3 mod 4 | 1.002 1.002 1.000 |
| primes > 30 | 30-smooth | .972 .961 .958 |
| primes > 10 | 7-smooth | .945 .940 .926 |
| primes > 3 | 2^a 3^b | .917 .892 .894 |
| odd primes | 2^a | .971 .918 .892 |

**Law.** Renewals = sum over landings of the local density of the target set, to within 10%. For "regular"
divergent S (prime density theta) this is exact to 0.3%. The decay exponent is therefore determined by two things:
- the S-free density at the landing scale: (log y)^{-theta} for density theta, and Psi(y,Y)/y for class 1 = the
  Y-smooth numbers;
- the distribution of landing scales: linear for chain-like worlds, sublinear (max ~ n^{0.6}) for the thin-class-1
  worlds.
Example: for primes = 1 mod 4 the landings are linear, so R(N) ≍ N (log N)^{-1/2}.
The original obeys the same law: new primes = sum over new values of 1/log v to 0.1% (REPORT E7). Its
N/(log N)^4 comes from the target being NEW primes only, which survive at density ~ 1/log v only above the
frontier.
So the ladder interpolates consistently: in every world the landings are arithmetically generic for the renewal
target, and only the target's density and the landing scale change. The thin-target worlds show a 5-10% deficit:
small values land slightly less often on smooth targets than random.

## 10. Divergent worlds proved: divisibility blind to a finite set of primes (transplant of 04 §27)

For a finite set E of primes let S = (all primes) \ E. proj_S, written div_{-E}: a(j) R a(n) iff g(a(j)) | g(a(n)),
where g(m) = m with all prime factors in E removed (the E-free part).
- E = {} is the original problem.
- E = {2} is the "odd world" of 3.6 (classes = odd parts, class 1 = powers of 2).
- E = {2,3} is "primes > 3", whose class 1 = {2^a 3^b}.
- Here sum_{p in S} 1/p = inf, so these are divergent worlds: §3 does not apply, and 3.6 listed them as open.

**Theorem 10.1** [proved, conditional only on the correctness of 04 §27, which I refereed in §8].
For every finite E and seed 1, div_{-E} satisfies the conjecture: infinitely many terms are E-smooth (class 1),
and every positive integer appears.

The proof is the §27 chain in class form. Elements become classes s = g(m) (E-free numbers), and "occurrence"
becomes class occupation co_n(s) = #{j <= n : g(a(j)) = s}. The successor is
a(n+1) = sum_{d | g(a(n))} co_n(d), with d running over E-free divisors.
0. Basic facts. a(n) <= n+1. G1/G2 hold, so pairs are injective (F3). The k-th class-1 term outputs k (Lemma 3.1),
   so it suffices to refute CF_E: "only finitely many E-smooth terms".
1. **Theorem E (class form).** If (I) #{n <= N : a(n) <= N^{0.85}} < N/4 and (II) every E-free d < N^{0.7} has
   co_N(d) <= N^{0.84}, contradiction.
   - Each n in B has an E-free d | g(a(n)) with co_N(d) > N^{0.84}, because tau(g(a(n))) <= N^{0.01}.
   - Not (II): d >= N^{0.7}, so g(a(n)) = d·k with k <= N^{0.3}, and a(n) = e·d·k with e E-smooth, e <= N.
   - The number of E-smooth e <= N is <= (1 + log2 N)^{|E|}. So |H'| <= 2N^{0.16}·N^{0.3}·(1 + log2 N)^{|E|} <= N^{0.47}.
   - The pair count gives N/2 - 3 <= N^{0.94}: false. (This is the ONLY place where finiteness of E, more
     precisely polylog many E-smooth numbers, is used in Steps 1-3.)
2. **Density lemma.** Phi = {m : Omega(g(m)) < K} contains {m : Omega(m) < K}, so L5 holds verbatim.
3. **Theorem F (class form).** Let X_N = #{n in (N^{0.8}, N] : Omega(g(a(n))) < K}; class-1 terms are
   exceptional (Omega = 0).
   - L6: the counter of class v sweeps J_v of length h(v) + P(v), where P(v) now includes the visits to class 1.
     Hence #(Phi ∩ J_v) <= P(v) + x(v), and h(v) <= kappa P(v) + E + 2x(v).
   - L7 over E-free v <= N+1: the e = 1 term contributes kappa·h(1)·(1 + log W) <= h(1) <= X_N + 1.
   - So S <= 2(E(1 + log(N+1)) + 3(X_N + 1)).
   - L8: a(n) <= N^{0.85} implies g(a(n)) <= N^{0.85}, so #{n <= N : a(n) <= N^{0.85}} <= T+1 + h(1) + sum_{v<=N^{0.85}} h(v),
     and co_N(d) <= T+1 + d·S. Both alternatives of E fail if X_N < N^{0.1}. Hence X_N >= N^{0.1}, unconditionally.
   - Numerical check of the class-form L6 in the odd world: 0 violations in 900 tests (`test_L6_odd.py`,
     N = 3e4).
4. **Theorem A (class form, under CF_E).** Let T be the last class-1 term.
   (a) Every class is visited finitely often. Otherwise, take a divisor-minimal recurring class. Its successors
       are eventually all integers >= some K0, among them E-smooth numbers (powers of any p in E), so class 1
       recurs.
   (b) Minimal classes are finite. A minimal class c (no class 1 < c' | c, c' != c, ever visited) first visited
       after T outputs K_T(1) + 1, a fixed integer, which occurs only finitely often by (a).
   (c) Every visited class > 1 is divisible by a minimal class. Let P be the product of their primes (all in S).
       Among j(P) consecutive integers one, y, is coprime to P. If y is a successor after T, then g(y) is coprime to
       P, so g(y) = 1, a class-1 term after T: impossible. So runs of consecutive successors of class-v visits
       (G3: no proper-subclass visit in between, in particular no class-1 visit) are shorter than J = j(P).
   (d) Hence co(v) <= J(C_0 + P(v)), with C_0 = 1 + co_inf(1) (class-1 visits before T separate runs too).
       Unfolding: co(v) <= C_0·sum_t J^t f_t(v) <= C_0·W(JW)^W, W = Omega(v).
5. **Closing.**
   - By 3 there are >= N^{0.1} terms in (N^{0.8}, N] with Omega(g(a(n))) < K. Each has successor
     <= co(1) + 2^K·max_{Omega(d) < K} co(d) <= V, with log V = O(K log K).
   - The total occurrences ever of values <= V are <= sum_{E-free d <= V} co(d) = N^{o(1)}.
   - Contradiction for large N. QED.

**Remarks.**
- The odd world needed landings EXACTLY on powers of 2 (item (3): "do the counts hit powers of
  2 infinitely often?"). Answer: yes, and the proof is not 2-adic. It is pair injectivity plus Omega-filtration
  plus confinement.
- Where it stops: Theorem E needs few E-smooth numbers below N, at most N^{c} with c small (c < 0.04 with the
  constants above). So it also covers E infinite but very thin (#E-smooth <= N is N^{o(1)}).
- It does NOT cover E of positive relative density, e.g. S = primes = 1 mod 4 with E = primes = 3 mod 4 and 2:
  E-smooth numbers <= N number about N/(log N)^{1/2}, and H' is no longer small.
- Revised boundary picture for proj_S:
  - provable if S is thin (sum_{p in S} 1/p < inf, §3: compression), or if the complement E is thin
    (#E-smooth <= N = N^{o(1)}, this section: injectivity);
  - open when both S and E are "thick" (e.g. the mod-4 splittings), and for the Omega-world and merge_Y. Those
    have infinite classes in the Omega direction.
- Empirically consistent: all div_{-E} worlds renew (3.6: E = {2} N^{0.47}, E = {2,3} N^{0.52}, E = primes <= 7
  N^{0.56}, E = primes <= 29 N^{0.64}).

### 10.2 Correction and strengthening: finiteness of E is not needed

In Theorem E (class form) the bound on H' does not need any count of E-smooth numbers:
- a(n) = d·m with d a heavy class >= N^{0.7} (d | g(a(n)) | a(n)) and m = a(n)/d <= N^{0.3};
- so H' subset {d·m : d heavy, m <= N^{0.3}} and |H'| <= 2N^{0.16}·N^{0.3}, exactly as in the original.
Every other step of §10 was already independent of E:
- L5: Omega(g(m)) <= Omega(m).
- L6/L7: the class-1 visits are exceptional.
- Theorem A(a): the successors of a minimal recurring class are all integers >= K0. These contain powers of any p in
  E, so E nonempty suffices.
- Theorem A(b)-(d) and the closing.

**Theorem 10.2** [proved, conditional only on 04 §27 as refereed in §8]. For EVERY set S of primes other than the set
of all primes (i.e. E nonempty, finite or infinite, of any density), proj_S satisfies the conjecture: infinitely
many S-free terms, and every positive integer appears (seed 1). Together with §27 (S = all primes), **every proj_S
world satisfies the conjecture.**
This supersedes Theorems 3.3, 3.5 and 10.1 as statements (their proofs remain independent and stronger in form:
the bootstrap of §3 needs no Omega-filtration and no confinement). It settles all the divergent worlds of 3.6
(primes = 1 or 3 mod 4, primes > Y, odd primes). The "thick-thick open region" of 10.1's remarks is withdrawn.

Consequences for the landscape:
- The two methods are not complementary after all; the E/F chain is strictly more general for divisor-type class
  maps. What it needs is (R1') a successor that is a sum over the class-divisors of g(a(n)) (at most tau(a(n))
  terms), with g(a(n)) | a(n), so that a heavy class determines the term up to a cofactor <= N^{0.3}; plus (R5)
  confinement.
- **rad world** (a(j) R a(n) iff rad(a(j)) | rad(a(n)); class map rad). R1' holds: a heavy squarefree class d | rad(a(n))
  divides a(n), and there are 2^{omega} class-divisors. L5 holds with Omega(rad m) <= Omega(m). Confinement:
  minimal classes are the primes seen; a successor coprime to P would have class 1, i.e. equal 1. So the chain
  applies, and the rad world satisfies "some class recurs, hence every large integer appears" [proved modulo §27].
- **Still not covered:**
  - The Omega-world: classes Omega(m) do not divide m, so there is no Theorem A-type confinement. The prime gaps
    replace Jacobsthal, and the run bound is only N^{0.525}.
  - merge_Y: there is a chain direction k.
  - squarefree enumeration: Jacobsthal holds only conditionally.
  - bits: a heavy submask does not determine its supermasks up to a small cofactor.
  - gcd > 1.
  - a(j) | 2a(n): confinement not yet derived.
  - The tree: confinement fails, and the conclusion is false there.

### 10.3 The Omega-world reduces to a prime-gap hypothesis

Omega-world: a(n+1) = #{j <= n : Omega(a(j)) <= Omega(a(n))}; classes k = Omega, forming a chain. As in 3.10, every
integer >= 2 appears <=> infinitely many prime terms (CF = finitely many). Let G(x) = the maximal gap between
consecutive primes below x.

**Proposition 10.3** [proved; elementary apart from L5]. If G(x) <= x^{c/log log x} for a suitable absolute c > 0
and all large x, then the Omega-world satisfies the conjecture. Cramer's conjecture G(x) = O(log^2 x) is far more
than enough. The best unconditional bound, G(x) <= x^{0.525}, is not enough.

Proof. Assume CF; let T be the last prime term. Let N be large, t_0 = N^{0.8}, K = ceil(1000 log log N),
E = N^{0.01}, and co_N(k) = #{n <= N : Omega(a(n)) = k}.
1. **Confinement replaces Theorem A.**
   - Between two maximal runs of consecutive successors of class-k visits (up to time N) there is a visit to a
     class < k.
   - Inside a run the successors are consecutive integers <= N+1 (G3). After T they are not prime, so a run lies in a
     prime gap and has length <= G(N+1).
   - Hence co_N(k) <= (G(N+1)+1)·(C + sum_{k'<k} co_N(k')), with C counting the runs before T. So
     V := sum_{k<K} co_N(k) <= C'(G(N+1)+2)^K.
2. **Sweep (L6 for the chain).** For k >= K let h(k) = #visits to class k in (t_0, N], and
   P(k) = #visits in (t_0, N] to classes < k, which is <= sum_{K<=k'<k} h(k') + V.
   - The counter of class k sweeps J_k subset [1, N+1] of length h(k) + P(k).
   - An integer y in J_k with Omega(y) < K hit at a class-k visit is a successor that visits a class < K; there
     are <= V + 1 of these, call them x(k).
   - With L5 (density 1 - eta in intervals of length >= E, eta log N -> 0):
     h(k) <= kappa·(sum_{K<=k'<k} h(k')) + A, with A = kappa V + E + 2(V+1) and kappa = eta/(1-eta).
3. **Chain recursion.** The classes after K form a chain of length <= log2(N+1) - K. So
   sum_k h(k) <= A·log2(N+1)·(1+kappa)^{log2 N} <= 2A log N, since kappa log N <= 1/2.
   This replaces L7 and Theorem E: a one-dimensional class space needs no pair count.
4. **Contradiction.** N - t_0 <= sum_{k >= K} h(k) + V <= 2 log N·(N^{0.01} + 4V) + V. This is false once
   V <= N^{0.9}, which holds if (G(N+1)+2)^K <= N^{0.8}, i.e. log G(N) <= 0.0008·log N / log log N. QED.

**Meaning.**
- In the Omega-world the arithmetic input "Jacobsthal" of the original is replaced by "prime gaps".
- What is needed is G(x) = x^{o(1/log log x)}, about 1/log log x of the exponent of the best known bound.
- This explains why the Omega-world and merge_Y (renewal also through primes, same structure) resisted both
  methods: their confinement is the distribution of primes in short intervals, not a periodic sieve.
- Lead (a) is therefore closed in conditional form.
- merge_Y [conj, same proof expected]: the confinement there is "runs of consecutive successors avoid primes > Y",
  so it needs the same gap hypothesis.

### 10.4 Squarefree enumeration and a(j) | 2a(n)

- **Squarefree enumeration.** Theorem E, L5-L8 carry over in index form. Confinement needs the following: among
  J(N) consecutive squarefree numbers <= 2N, one is coprime to P, with J(N) = N^{o(1/K)}. This is a
  squarefree-gaps-coprime-to-P statement; the known short-interval results give only J(N) <= N^{1/5+o(1)}. So the
  world is proved conditionally, exactly parallel to 10.3.
- **a(j) | 2a(n)** (renewal value 4). The naive confinement fails. Descending chains of value-divisors of 2y can
  end at a minimal power of 2 (e.g. y=10: 4 | 20) even for odd y, so "every value shares a prime with P" is not
  available. Status: open for the chain; true by data.

## 11. A rigorous fake world for renewal: the tree

**Theorem T** [proved]. In the tree world (x <= y iff x = floor(y / 2^j) for some j >= 0, seed 1) no value occurs
infinitely often. Since down-sets are finite, the sequence is unbounded (§7), hence F(n) -> inf.

Proof.
1. Suppose some value recurs. Let v* be a minimal recurring value (w.r.t. the ancestor order). Its proper
   ancestors are visited finitely often, so by G3 the successors of its visits are eventually K'+1, K'+2, ...: the
   i-th late visit at time t_i outputs K'+i. In particular all of (K', K'+i] has appeared by time t_i + 1.
2. Let z_i = F(t_{i+1} - 1) be the predecessor of the next visit, so count_{t}(z_i) = v* at t = t_{i+1} - 1.
   By G2 each z produces v* at most once, so the z_i are pairwise distinct.
3. For i large, t >= t_i + 1. Every ancestor of z_i lying in (K', K'+i] has occurred by time t and contributes >= 1
   to count_t(z_i). The ancestor chain z, floor(z/2), floor(z/4), ... meets (K', min(z, K'+i)] in at least
   log2(min(z, K'+i) / (K'+1)) - 1 points.
4. So count_t(z_i) > v* as soon as z_i > 2^{v*+2}(K'+1) and i > 2^{v*+2}(K'+1). Only finitely many distinct z_i
   remain possible, and each is used once. This contradicts the infinitely many visits to v*. QED.

**Role.** The tree satisfies:
- R1: down-sets of size log2 y + 1.
- R2/R3: reflexive counting, pair injectivity.
- Finitely many minimal values ({2, 3}).
Yet "some value recurs", the conclusion of the §27 chain and equivalent to the conjecture in the divisor world, is
FALSE there.
- What fails is exactly Jacobsthal-confinement (R5): every integer >= 2 lies above a minimal value, so no run of
  successors is ever forced to leave the confined region.
- Proof mechanism: every large element has an ancestor in every dyadic scale. Its down-set is thin (log size) but
  spread over all scales, so counts of late terms grow like log of the range already filled.
- In the divisor lattice the opposite holds: primes have down-set {1, p}, frozen at mass 2, which is what makes
  renewal possible and, with Jacobsthal, forced.
So the tree is the non-degenerate fake world requested in step 4 of the programme, for the renewal half of the
conjecture. Every value still appears (measured, §7), so it is not a fake world for "every integer appears".

### 7.1 Tree: closed form of the frozen multiplicities [measured; exact for all v < 1079 at N = 3e6]

Let f(v) be the final number of occurrences of v. Then:
- f(1..16) = 2,1,2,3,4,4,5,6,7,8,8,8,9,10,10,12.
- For m >= 4: f(2^{m+1}) = f(2^m) + 3·2^{m-2}.
- For 1 <= r < 2^m, with h(r) = min(2^{floor(log2 r)}, 2^{m-2}):
  - f(2^m + r) = f(2^m) + h(r) for r <= 2^{m-1};
  - f(2^m + r) = f(2^m) + 2^{m-2} + h(r - 2^{m-1}) for r > 2^{m-1}.
Consequences:
- f(v) ~ (3/4)·v^{1}·(1 + O(1)) along powers of 2: f(2^m) = 3·2^{m-2}.
- sum_{v <= M} f(v) ~ M^2/2, consistent with M_n ~ 2 sqrt(n).
(`compute/variants/tree_formula.py`.) A proof would be an induction over dyadic blocks with the phase structure of
§7. Theorem T already gives the qualitative statement (finite multiplicities). "Every value appears" remains
measured (new maxima are always max+1, to 2e6).

### 11.2 Theorem T2: every value appears in the tree world [own; refereed (notes/07); MACHINE-CHECKED: Tree/AllAppear.lean, `every_value_occurs`]

Notation:
- count_n(y) = sum_{i >= 0} occ_n(floor(y/2^i)), so a(n+1) = count_n(a(n)).
- U_{-1} = 12, U_0 = 16, d_0 = 4, d_1 = 8, d_{k+1} = 2 d_{k-1}, U_{k+1} = U_k + d_{k+1}. This gives
  U = 12, 16, 24, 32, 48, 64, 96, 128, 192, ... and d = 4, 8, 8, 16, 16, 32, ... .
  - Each d_k is a power of 2 and d_k ∈ {d_{k-1}, 2d_{k-1}}.
  - U_{k+1} = 2U_{k-1}, by induction from 24 = 2·12 and 32 = 2·16.
- W_k = [L_k, U_k] with L_k = U_{k-1} + 1.

**Invariant I_k** (at a time τ_k with a(τ_k) = L_k; all counts use the occurrences before τ_k):
- (a) the values so far are exactly [1, U_k];
- (b) count(w) = U_{k-1} for L_k <= w <= U_k - 1, and count(U_k) = U_{k-1} + 1;
- (c) count(U_{k-2}) = U_{k-1}, count(U_{k-1}) = U_k, and count(U_{k-2} + r) = U_{k-1} + 2^{floor(log2 r)+1} - 1
  for 1 <= r <= d_{k-1} - 1.

**Theorem T2.** I_1 holds (τ_1 = 114, U_1 = 24). If I_k holds, then during [τ_k, τ_{k+1}) only values in
[L_k, U_{k+1}] occur, and I_{k+1} holds. Consequently the set of values is always an initial segment, new maxima are
always max + 1, and **every positive integer occurs**. Together with Theorem T (no value recurs), the tree world is a
rigorous example where "every value appears" holds and "some value recurs" fails.

*Proof.*
0. **Frozen offsets.** Every value v occurring in epoch k satisfies v <= U_{k+1} = 2U_{k-1}, so its proper ancestors
   are <= U_{k-1} < L_k, and these are not visited in the epoch (to be shown along the way). Hence for such v,
   count(v) = α(v) + occ(v), with α(v) = count(floor(v/2)) frozen at time τ_k. Within the epoch the visited values
   form an antichain for the ancestor order.
1. **Sweep.** Pass u, for u = L_k, ..., U_k - 1, starts with the term u under the precondition
   count(w) = u - 1 on [u, U_k - 1] and count(U_k) = u. This is I_k(b) for u = L_k.
   - The pass reads u, u, u+1, u, u+2, ..., u, U_k, followed by the term u+1: each visit to u raises count(u) by one,
     and each w in (u, U_k) has count u after its visit.
   - The last visit, to U_k, raises count(U_k) to u + 1, which is the term opening pass u+1, with the precondition
     restored on [u+1, U_k - 1].
   - Pass U_k - 1 ends with the terms U_k, U_k, U_k + 1.
   After the sweep: count(w) = U_k on [L_k, U_k - 1]. (u is visited 1 + (U_k - u) times in its pass, starting from
   count u - 1.) Also count(U_k) = U_k + 1.
2. **New values.** Let v = U_k + j, j >= 1. Then floor(v/2) = U_{k-2} + floor(j/2), because U_k = 2U_{k-2}. By
   I_k(c), α(v) + 1 =: ℓ_v equals:
   - L_k for j = 1;
   - U_{k-1} + 2^{floor(log2 j)} for 2 <= j <= 2d_{k-1} - 1;
   - U_k + 1 for j = 2d_{k-1}.
   In particular ℓ_v is nondecreasing and lies in [L_k, U_k] for j <= 2d_{k-1} - 1, since 2^{floor(log2 j)} <= d_{k-1} <= d_k.
3. **B-passes.** For 1 <= j <= 2d_{k-1} - 1 the pass of v reads v, ℓ_v, v, ℓ_v + 1, ..., v, U_k, followed by the term
   v + 1. The precondition is count(w) = v - 1 on [ℓ_v, U_k - 1] and count(U_k) = v; it holds at j = 1 by step 1,
   and it is preserved because ℓ_v is nondecreasing.
   - The first visit to v gives count α(v) + 1 = ℓ_v.
   - Each w in [ℓ_v, U_k - 1] then has count v.
   - The k-th visit to v gives ℓ_v + k - 1.
   - The visit to U_k gives v + 1.
   After the pass, count(v) = ℓ_v - 1 + (U_k - ℓ_v + 1) = U_k.
4. **End of the epoch.** At j* = 2d_{k-1}, v* = U_k + 2d_{k-1} = U_k + d_{k+1} = U_{k+1}. Its first visit gives
   count α(v*) + 1 = U_k + 1 = L_{k+1}. The term L_{k+1}, at time τ_{k+1}, has count U_k before it.
5. **Check of I_{k+1}.**
   - (a): the values are [1, U_{k+1}].
   - (b): every v in [L_{k+1}, U_{k+1} - 1] has count U_k, and count(U_{k+1}) = U_k + 1.
   - (c), first part: count(U_{k-1}) = U_k is unchanged (U_{k-1} < L_k was not visited). count(U_k) = v* = U_{k+1},
     because the last B-pass left count(U_k) = (U_{k+1} - 1) + 1.
   - (c), second part: for w = U_{k-1} + r with 1 <= r <= d_k - 1, count(w) = U_k + #{ j <= 2d_{k-1} - 1 :
     2^{floor(log2 j)} <= r } = U_k + 2^{floor(log2 r)+1} - 1. This uses 2^{floor(log2 r)} <= d_{k-1}, which follows
     from r < d_k <= 2d_{k-1}.
   - Only values >= L_k were visited, which justifies step 0. ∎

**Checks.**
- The base case I_1 (time 114) is checked by direct computation.
- `compute/variants/tree_check.py` verifies (a), (b), (c) and the freezing claim at every τ_k up to U = 3072
  (15 epochs, N = 3e6). There are no failures.
- Consequences: within epoch k there are about U_k·d_k/2 + ... steps; M_n ~ 2 sqrt(n); and the closed form of §7.1
  for the final multiplicities follows from steps 1-3 (occ(w) = final count minus α(w)).

## 12. Density zero of every value (MathOverflow question (3))

Notation as in the main paper: occ_N(v) = #{n <= N : F(n) = v}. For n >= 1, F(n+1) = 2 + k + Q with k = occ_n(x),
x = F(n), and Q = Q_n(x) = sum_{d | x, 1 < d < x} occ_n(d). Let Φ(X, y) = #{2 <= m <= X : every prime factor of m
exceeds y}.

**Theorem D3** [own; numerically checked]. occ_N(3) = o(N). Quantitatively, occ_N(3) <= 2Φ(N, occ_N(3)/2) + O(1),
and hence occ_N(3) = O(N / log N) by the standard sieve bound Φ(X, y) << X/log y (uniformly for 2 <= y <= X).
This is unconditional.

*Proof.*
1. **The times of 3.** Let t_1 < t_2 < ... be the times with F(t) = 3; t_1 = 3. Since the divisors of 3 are 1 and
   3, and occ(1) = 2, F(t_m + 1) = 2 + m. So the value m+2 has occurred by time t_m + 1.
2. **Predecessors.** Let x_m = F(t_m - 1). The equation 2 + k + Q = 3 forces k = 1 and Q = 0. So t_m - 1 is the FIRST
   occurrence of x_m, and no divisor d of x_m with 1 < d < x_m occurred before t_m - 1.
   - The x_m are distinct, being first occurrences at distinct times.
   - x_m <= t_m, since F(n) <= n + 1.
3. **Roughness.** For m >= 2, every integer in [2, m] occurred strictly before t_m - 1:
   - 2 occurred at time 2, and 3 at t_1. For 3 <= m' <= m, the value m' occurred at t_{m'-2} + 1 <= t_{m-2} + 1.
   - For m >= 3, t_m - 1 > t_{m-1}, because F(t_m - 1) = x_m is new while F(t_{m-1}) = 3 is not. Hence
     t_m - 1 > t_{m-1} >= t_{m-2} + 1.
   - For m = 2: x_2 = F(3) = 3.
   Since x_m is new at t_m - 1, x_m ∉ [2, m], so x_m > m. A prime factor p <= m of x_m would be a proper divisor that
   had occurred. Hence every prime factor of x_m exceeds m.
4. **Counting.** Let M = occ_N(3). The M/2 values x_m with M/2 < m <= M are distinct, (M/2)-rough, and <= N.
   So M/2 <= Φ(N, M/2) + 1.
   - Elementary density-zero version: for any fixed z <= M/2,
     Φ(N, M/2) <= Φ(N, z) <= N·prod_{p <= z}(1 - 1/p) + 2^{π(z)} (inclusion-exclusion).
     So limsup M/N <= 2 prod_{p<=z}(1-1/p) for every z, which tends to 0 because sum 1/p diverges.
   - Quantitative version: with Φ(X, y) << X/log y we get M log M << N, so M << N/log N. ∎
Check (`compute/variants/test_three.py`, N = 2e5): all 1,127 predecessors of 3 are first occurrences, and the m-th is
m-rough. 0 violations. Data: occ_N(3) = 663,902 at 1e9, against N/log N = 4.8e7, so the bound is far from sharp
(the truth is ~N/(log N)^4).

**Theorem D** [own; uses Theorem 1 (every positive integer occurs), now proved]. For every v, occ_N(v) = o(N). So no
value has positive density.

*Proof.* Fix v >= 3; occ(1) = 2 and occ(2) = 1, so those are trivial.
1. **Setup.** Let z be large, and let n_z be a time by which every integer in [2, z] has occurred. It exists by
   Theorem 1.
2. **Few small divisors.** Let n > n_z with F(n+1) = v, and let x = F(n) > z. Every divisor d of x with 2 <= d <= z
   is a proper divisor that has occurred, so it contributes >= 1 to Q. Since Q = v - 2 - k <= v - 3, x has at most
   v - 3 divisors in [2, z]. In particular x is divisible by at most v - 3 of the primes <= z.
3. **Injectivity.** By pair injectivity the x's with successor v are distinct. Hence
   occ_N(v) <= n_z + z + #{x <= N : x is divisible by fewer than v - 2 primes p <= z}.
4. **Density of the exceptional set.** The last set is periodic modulo P_z = prod_{p<=z} p, with density
     δ_z(v) = prod_{p<=z}(1 - 1/p) · sum_{T ⊂ {p<=z}, |T| <= v-3} prod_{p in T} 1/(p-1)
           <= prod_{p<=z}(1 - 1/p) · (1 + sum_{p<=z} 1/(p-1))^{v-3}
           << (log log z)^{v-3} / log z -> 0.
   So limsup occ_N(v)/N <= δ_z(v) for every z, and the limit is 0. ∎

**Remarks.**
- D3 is unconditional and self-contained; the general case needs Theorem 1 only to know that all small integers
  eventually occur. Without Theorem 1, the same proof gives: occ_N(v) = o(N) for every v such that the set of
  values contains [2, z] for arbitrarily large z (true iff Theorem 1).
- An effective rate for v >= 4 would need an effective n_z, i.e. an effective version of Theorem 1. For v = 3 the
  3-chain itself supplies the small values, which is why D3 is quantitative.
- The heuristic truth occ_N(v) ≍ N/(log N)^4 is far below both bounds. The loss is that we only use "x avoids
  small primes", while the true constraint is that x is a NEW value with no SEEN proper divisor at all.

### 12.1 An explicit form of D3, and the barrier at N/log N

**Theorem D3'** [own; numerically checked]. For all N: occ_N(3) <= π(N+1) + sqrt(N) + 1.
*Proof.*
- By D3, step 3, the predecessor x_m of the m-th 3 has all prime factors > m and is a first occurrence, with
  x_m <= t_m <= N for m <= occ_N(3).
- If x_m is composite then x_m >= (m+1)^2, so m < sqrt(N). Hence the m >= sqrt(N) have prime x_m.
- These primes are distinct and <= N+1. ∎
Check: no composite predecessor occurs up to 2e5 (all 1,127 are primes), and the bound holds (1,127 <= 18,432).

So occ_N(3) <= (1 + o(1)) N/log N. Reaching N/(log N)^2 or the true N/(log N)^4 needs a bound on the SIZE of the
new primes at time n below n/log n. That is a sublinear bound for the values that first appear by time N,
max_{n<=N} F(n) = o(N/log N) or similar. Data: max F ~ N^{0.86}.
- F(n+1) <= tau(F(n))·max_d occ_n(d), so such a bound is equivalent to a uniform bound on the multiplicities,
  max_d occ_n(d) <= n^{1-ε}.
- D gives o(n) only for each fixed d, and D3' gives n/log n only for d = 3.
- The second-layer idea (the predecessor u_m of x_m lands its counter on a prime) gives no extra saving. Each u can
  produce each prime at most once, but the u's are unconstrained, and Σ_u |J_u| is far larger than N.
This is the precise barrier: a uniform power saving for multiplicities.

### 12.2 Analogues in the other worlds

General principle [own]: if the counter of the bottom class tends to infinity, every value occurs only finitely
often.
- A class s outputs v only at a visit where K(s) = v. K(s) increases at each visit to s, so each class outputs v at
  most once.
- For classes s ≠ bottom, K_n(s) >= K_n(bottom) -> ∞, so eventually no class outputs v.
- In A124056 the bottom class {1} is frozen at 2, which is what allows recurrence.
Applications:
- proj_S (S ≠ all primes): K_n(1) = #class-1 terms -> ∞ by Theorem S.1, so every value occurs finitely often.
  Density zero is trivial; measured multiplicities are <= 15 at 1e7.
- Tree: every value occurs finitely often (Theorem T).
- Omega-world: if infinitely many terms are prime (conditional on the gap hypothesis of Prop. Ω), then
  K(1) = 2 + #prime terms -> ∞, so every value >= 3 occurs finitely often.
- rad and depth-k: the bottom class {1} is frozen, as in A124056, and renewal values recur. The proofs of D3/D
  carry over:
  - rad: a 3 comes from the first visit of a class whose proper subclasses are unseen, and the 3-chain gives
    roughness.
  - depth-k: the ball replaces the divisor set.
  [own, not written out in detail]
So "density zero" is a non-trivial statement only in worlds whose bottom class is frozen, which are exactly the
worlds where some value recurs.

### 12.3 Making D effective (superseded by 12.4)

D has the explicit form occ_N(v) <= t_z + N·δ_z(v) + prod_{p<=z} p, where t_z is the time of the z-th 3. After t_z
all of [2, z+1] have occurred. An effective upper bound on t_z can be obtained from the finite-prefix lemma of
trureturing #31349: a prefix of length N avoiding all h > 1 with h ≡ 1 (mod q) has M_N <= B_q, while M_N >= sqrt N.
- Taking q = y!, a term h ≡ 1 (mod q), h > 1, has all prime factors > y.
- A value m dividing h that is minimal among the values seen so far has the same property, and its first occurrence
  is followed by 3.
- Iterating with y_{i+1} = m_i gives z distinct 3s by time max_i B_{q(y_i)}^2.
This is effective but extremely slow. I have asked notes/06 (notes/06 Part 7) for a sharper finite-horizon
bound; to be completed.


### 12.4 Theorem D made effective (via 04 §31, Theorem H)

**Theorem D-eff** [own; uses 04 §31.3, refereed CORRECT by notes/06]. For every v >= 3 there are explicit constants
such that, for all large N,
  occ_N(v) <= C_v·N·(log log log* N)^{v-3} / log log* N.
(For v = 3, Theorem D3' gives the far better π(N+1) + sqrt(N) + 1.)
*Proof.*
1. Let t_z be the time of the z-th 3. By §31.3, t_{i+1} <= Φ(t_i) + 1 with Φ(T) = max(N_F, exp(C' T^2 (log T)^4)).
   Since log* Φ(T) <= log* T + 2, we get t_z <= N^{1/2} once z <= z(N) := floor((1/2 - ε) log* N) - C.
   (Each application of Φ adds at most 2 to log*, so z(N) applications starting from N_F stay below N^{1/2} for
   large N.)
2. After t_z + 1 all of [2, z+1] have occurred. As in Theorem D, a predecessor x > z+1 of v at a time n > t_z + 1 is
   divisible by at most v - 3 primes <= z. Such x are distinct by pair injectivity. The set of integers divisible by
   at most v - 3 primes <= z is periodic mod P_z = prod_{p<=z} p, with density δ_z(v), so
     occ_N(v) <= t_z + z + 2 + N·δ_z(v) + P_z.
3. With z = z(N): t_z <= N^{1/2}, and P_z = e^{O(z)} = N^{o(1)}. Also
   δ_z(v) <= prod_{p<=z}(1 - 1/p)·(1 + sum_{p<=z} 1/(p-1))^{v-3} << (log log z)^{v-3}/log z, with z ≍ log* N. ∎
So the rate is extremely slow (log* enters twice), but explicit. Any improvement of the lower bound for occ_N(3)
(the effective main theorem) feeds directly into this bound: with occ_N(3) >= f(N), take z ≈ min(f(N^{1/2}), (1/2) log N).

## 13. Referee report on notes/06 §6.4 (rank-lemma transplants): both CORRECT

Referee: notes/05. I re-derived both claims from the definitions before comparing them with the text, and
tested the unconditional forms of their finite inequalities numerically (`compute/variants/test_rank.py`).

### 13.1 (b) Omega-world, unconditional: CORRECT
- **Setup.** Assume finitely many prime terms, the last at T_p, and let S_k(t) = #{j <= t : Omega(a(j)) <= k}.
- **Rank lemma.** By unit steps, each rank r in [1, S_k(t)] equals S_k(i) for exactly one i <= t with
  Omega(a(i)) <= k. If Omega(a(i)) = k, then a(i+1) = S_k(i) = r. So a prime rank r is held by a level < k, or by
  a level-k index i with a(i+1) prime, which forces i + 1 <= T_p. Hence π(S_k(t)) <= S_{k-1}(t) + T_p.
- **Chebyshev.** π(D) >= D/(2 log D) gives S_k <= 2 log(N+1)(S_{k-1} + T_p) + 2 with S_0 = 2. So
  V := S_{K-1}(N) <= (C log N)^K (T_p + 2) = exp(O(log log N · log log log N)) = N^{o(1)}.
- **Rest of the argument.** Steps 2–4 of 08b §3 use only V <= N^{0.9}, and the exceptions x(k) <= V + 1.
- Test: π(S_k(t)) <= S_{k-1}(t) + #{i <= t : Omega(a(i)) = k, a(i+1) prime} holds in 287/287 (t, k) tests (N = 4e4).
- **Verdict:** Proposition Ω becomes unconditional. This is the theorem stated in 08b. Credit: the rank idea is from
  the prior proof (trureturing #31349, §1); the hybrid with our window sweep is notes/06's.

### 13.2 (a) Squarefree-enumeration world: CORRECT
Work in index form: e(m) is the m-th squarefree number, and m R m' iff e(m) | e(m').
1. **Basic facts.** Reflexivity gives unit steps, pair injectivity and M_N >= sqrt N. e(3) = 3 has index-divisors
   {1, 3}, so the k-th 3 is followed by 2 + k. The first occurrence of a minimal value (no other value's e-image
   properly divides its e-image) is followed by 3.
2. **Confinement.** If 3 occurs finitely often, the minimal values are finite. Every value >= 2 has a minimal value
   below it, by descent. So with P the product of their e-images' primes, no term m >= 2 has gcd(e(m), P) = 1.
   This holds for all times.
3. **Density.** #{2 <= j <= D : gcd(e(j), P) = 1} >= ρ_P D - C_P sqrt(D), with ρ_P = prod_{p|P} p/(p+1). This is the
   standard count of squarefree numbers coprime to P, up to e(D) ~ (π^2/6) D, with error O_P(sqrt X).
4. **Rank lemma.** Every forbidden rank in [1, D_t(v)] is held by a proper index-divisor visit, because otherwise
   the next term would be forbidden. Hence D_t(v) <= A_0(1 + sum_{u proper} c_t(u)).
5. **Weight induction.** Take W(v) = A^ω ω! with ω = ω(e(v)) and W(1) = 1. Then
   sum_{proper} W = sum_{j<ω} (ω!/(ω-j)!) A^j <= (e-1)·ω! A^{ω-1}.
   With A >= 6A_0 this gives D_t(v) <= 2W(v), by induction on ω. (Base: D_t(1) = c_t(1) <= 2.)
6. **Weighted moments and maximum** (prior proof §2–3, transplanted):
   - W(v) <= C e(v)^r <= C(2v)^r, since ω! A^ω is below a fixed power of the primorial of ω.
   - H_σ = sum_v W(v)^s v^{-σ} <= C sum_k A^{ks}(k!)^{s-1} P(σ)^k < ∞ for s < 1.
   - The distinct predecessors of the occurrences of d are indices v <= M with 2W(v) >= d.
   - The final step uses τ(e(v)) = 2^{ω(e(v))} = M^{o(1)}.
   - So M_N is bounded by a constant depending on P, contradicting M_N >= sqrt N.
7. **Conclusion.** 3 recurs, hence every positive integer occurs.
- Test: the unconditional rank inequality
  #{2 <= j <= D_t(v) : gcd(e(j), P) = 1} <= #{proper-divisor visits} + #{own visits with forbidden successor}
  holds in 3,843/3,843 tests (P = 6, 30, 210; N = 4e4).
- **Verdict:** CORRECT. The squarefree world moves from "conditional" to "proved" (credit as in 13.1).

**13.2′ Addendum (2026-12-05): referee of the theory notes' three CHANGED steps (notes/03 §4d), and the Lean status.**

*(iii) Density without Möbius.*
- A squarefree s ≤ X factors uniquely as s = g·b with g = gcd(s, Q). Then b = s/g is squarefree, coprime to Q,
  and ≤ X: its primes are exactly the primes of s that do not divide Q, each to the first power.
- So s ↦ (g, b) is injective with g ∣ Q, which gives #{sqf ≤ X} ≤ τ(Q)·#{sqf ≤ X : (·, Q) = 1}.
- The transfer through the increasing enumeration e is exact.
- The rank lemma only needs a positive constant ρ = 1/τ(Q) (06 §6.4(a)(iii)).
- CORRECT.

*(v) Weight W(k) = 2(3A)^k k!.*
- Σ_{j<k} C(k,j) W(j) = 2 Σ_{j<k} (k!/(k−j)!)(3A)^j ≤ 2·k!·((3A)^k − 1)/(3A − 1).
- Since 3A − 1 ≥ 2A for A ≥ 1: A(1 + Σ) ≤ A + k!((3A)^k − 1) ≤ 2(3A)^k k!. This uses A ≤ k!(3A)^k for k ≥ 1.
- The proper divisors of a squarefree s with ω = j number at most C(ω s, j). Base: cnt(1) ≤ 2 = W(0).
- CORRECT.

*Stage 2, no fractional moment.*
- count_omega_ge.
  - Each sqf s with ω(s) ≥ k is a multiple of ∏P for a k-set P of its primes.
  - So the count is ≤ X·e_k(1/p), and k!·e_k ≤ L^k. CORRECT.
- e(M) ≤ 4M + 4.
  - The non-squarefree integers ≤ X number ≤ X/4 + X·Σ_{odd m ≥ 3} 1/m² ≤ 3X/4, by the telescoping bound.
  - Hence #{sqf ≤ X} ≥ X/4. CORRECT.
- Case u ≤ μ⁴.
  - W(ω s) ≤ 2 s^{c+1}, using (3A)^k ≤ (2^k)^c ≤ s^c and k! ≤ s for squarefree s with k primes.
  - With e(u) ≤ 8u this gives ≤ 2·8^{c+1} μ^{4(c+1)} ≤ 2·8^{c+1} μ^{4q−2}. CORRECT; the stated bound has slack.
- Case u > μ⁴.
  - Distinct occurrences of u have distinct predecessors, by pair injectivity, which holds in RW.
  - A predecessor v has u ≤ A(1 + Σ_{j<ω} C(ω,j) W(j)) ≤ W(ω(e v)), so ω(e v) ≥ k.
  - Hence occ(u) ≤ 1 + #{sqf ≤ e(M) : ω ≥ k} ≤ 1 + e(M) L^k/k!.
  - With 1/k! ≤ 2(3A)^k/u (from u ≤ W(k)), this is ≤ 1 + 16 M (3AL)^k/u ≤ 1 + 16 μ^{4q−2}.
  - The last step uses (3AL)^k ≤ μ², which follows from (k−1)! < W(k−1)/2 < u ≤ M and NT.sqf_N1.
  - CORRECT.
- Closing.
  - M = Σ occ(u) over ≤ 2^{ω(e v)} ≤ μ related values (NT.sqf_N2). So μ^{4q} ≤ K μ^{4q−1}, and M is bounded.
  - This contradicts N ≤ (max)². CORRECT.

*Verdict:* all three changes are CORRECT. They simplify 06 §6.4(a): no Möbius, no √X, no fractional moment.

*Lean.* I re-ran `lean/AxCheck/AxSqf.lean` against the current build on 2026-12-05. `Sqf.sqf_theoremA`,
`Sqf.three_recurs`, `Sqf.sqf_all_appear` and `Sqf.sqf_all_appear'` depend only on [propext, Classical.choice,
Quot.sound]. The definition-free form is: f 0 = 1 and f(n+1) = #{j ≤ n : nth Squarefree (f j − 1) ∣ nth Squarefree
(f n − 1)} imply that every k ≥ 1 occurs. **The squarefree world is [Lean].**

Lesson for the scope paper: our chain needed confinement in EVERY interval (bounded runs), while the rank lemma reads
the counter from time 0 and needs only positive lower density on initial segments. This is strictly weaker, and it is
exactly what settles both worlds.

## 14. merge_Y is settled (hybrid: rank lemma on low classes + window sweep on high classes)

merge_Y (§3.9): Y >= 1 fixed; class(m) = (s, k) = (g_Y(m), Omega_{>Y}(m)); order (s,k) <= (s',k') iff s | s' and k <= k';
a(n+1) = K_n(class(a(n))) with K_n(c) = #{j <= n : class(a(j)) <= c}. Class (1,0) = {1} occurs twice. Class (1,1)
is the set of primes > Y. Its i-th visit outputs 2 + i, so every integer >= 3 occurs iff infinitely many terms are
primes > Y. (Y = 1 is the Omega-world.)

**Theorem M** [own; credit: rank lemma from the prior proof (trureturing #31349), hybrid pattern of notes/06's notes/06 §6.4(b)]. For every Y, infinitely many terms of merge_Y are primes > Y, and every positive
integer occurs.

*Proof.* Assume CF: the last prime > Y occurs at time T_p. Let N be large and L = log(N+1).
Parameters:
- A = π(Y) + 3.
- K = O_A(log log N), chosen so that the density lemma holds with η = L^{-A}. In the main paper's Lemma 5.4 take
  j = ⌈(A+13) log L / log(3/2)⌉ and K = 200j; Rankin then gives R <= L^{-A-1}.
- E = N^{0.01}, κ = η/(1-η).
A class (s, k) is LOW if k < K and Omega(s) < K, and HIGH otherwise. Every integer with Omega(m) < K has a low
class, so Φ := {m : class(m) low} contains {Omega(m) < K}.

1. **Rank lemma on all classes.** For a class c and t <= N, every prime rank r in (Y, K_t(c)] equals K_t(i) for a
   unique i <= t with class(a(i)) <= c.
   - If class(a(i)) = c, then a(i+1) = r is a prime > Y, so i + 1 <= T_p.
   - Hence π(K_t(c)) - π(Y) <= U*(c) + T_p, where U*(c) is the number of visits up to N to classes strictly below c.
   - Chebyshev gives K_N(c) <= 2L(U*(c) + T_p + π(Y)) + 2.
   - The strict down-set of (s,k) is the union of the down-sets of its lower covers (s, k-1) and (s/p, k), p | s.
     There are at most 1 + π(Y) covers. So U(c) := K_N(c) satisfies U(c) <= 2L((1 + π(Y)) max_cover U + T_p + π(Y)) + 2.
   - By induction on k + Omega(s): U(s,k) <= (C_Y L)^{k + Omega(s) + 1}(T_p + 2).
   - There are at most K(K+1)^{π(Y)} low classes, each with k + Omega(s) < 2K, so
     V := #{visits up to N to low classes} <= K(K+1)^{π(Y)}(C_Y L)^{2K+1}(T_p + 2) = exp(O_Y((log log N)^2)) = N^{o(1)}.
2. **Window sweep on high classes.** For a high class c, let h(c) be the visits to c in (1, N], and P(c) the visits
   in (1, N] to classes strictly below c.
   - The counter of c sweeps J_c subset [1, N+1], of length h(c) + P(c).
   - An integer of Φ in J_c that is hit at an own visit is the successor of that visit, i.e. a visit to a low class.
     There are x(c) such visits, and sum_c x(c) <= V + 1.
   - With the density lemma: h(c) <= κ P(c) + E + 2x(c).
   - P(c) <= sum_{high c' < c} h(c') + V.
3. **Crude summation.** All visited classes have s <= N+1 and k <= log2(N+1), so there are at most
   Q := (log2 N + 2)^{π(Y)+1} classes.
   - Summing over high classes, H := sum_{high} h(c) <= κQ·H + Q(κV + E) + 2(V + 1).
   - Since κQ <= 2L^{-A}(L+2)^{π(Y)+1} <= 1/2 for large N, H <= 2Q(V + E) + 4V + 4 = N^{0.01 + o(1)}.
4. **Contradiction.** N - 1 <= H + V = N^{0.01+o(1)}, false for large N. ∎

**Remarks.**
- No Theorem E/F is needed. The class space is finite-dimensional, with polylog many classes, so the crude
  summation in step 3 replaces the weighted sum, and η = L^{-A} beats the number of classes. The same proof re-proves
  the Omega-world (Y = 1, Q = log N + 2) more simply.
- It cannot work for A124056: there the classes are the integers, Q ≍ N, and κQ < 1 is impossible.
- Numerical check (`compute/variants/test_mergeY.py`): the unconditional form
  π(K_t(c)) - π(Y) <= (K_t(c) - own_t(c)) + #{own visits with successor a prime > Y}
  holds in 644/644 (Y = 3) and 1,044/1,044 (Y = 10) tests, N = 2e4.

## 15. a(j) | 2a(n): status

**Data** [measured <= 1e7]. Sequence 1, 1, 2, 3, 4, 4, 5, 4, 6, 8, 7, 4, 8, ... .
- The values 1, 2, 3 occur 2, 1, 1 times.
- The renewal value is 4: occ(4) = 145, 659, 3,183, 17,175 at 1e4, 1e5, 1e6, 1e7. It is the most frequent value, and
  its last occurrence is at 9,999,819.
- mex = 480, 3,060, 17,263, 110,195 and max = 1,341, 7,684, 50,700, 354,042 at the same N.
- So "every integer occurs" is clearly supported (mex/max stays between 0.31 and 0.36), and 4 recurs at a rate
  similar to the original's 3.

**Structure** [proved, elementary].
- For n >= 2, a(n+1) = 3 + sum_{y | 2a(n), y >= 3} occ_n(y), since 1 occurs twice and 2 once.
- y | 2x iff o(y) | o(x) and v_2(y) <= v_2(x) + 1, where o is the odd part. The relation is reflexive but not
  transitive, because of the +1.
- A first occurrence of x outputs 4 iff no y ∉ {1, 2, x} with y | 2x has occurred. Since 4 occurs at time 4, every
  such x is odd.
- By Lemma 1.2 (minimal recurring value plus consecutive successors), "some value recurs" implies "every large
  integer occurs".

**Why neither method closes it** [analysis].
1. *Confinement.* Call an odd core u minimal if no value has odd core d with 1 < d | u, d ≠ u. The first value with
   core u, x = 2^a u, outputs 4 + sum_{2 <= i <= a+1} occ_n(2^i). This is a fixed value (4) only for odd x.
   - Case A: powers of 2 occur only finitely often in total. Then these outputs take finitely many values, each
     occurring finitely often under NoRec. So the minimal cores are finite, with odd product P.
     - Every late term other than a power of 2 has an odd prime in common with P, so late terms avoid
       {y ≡ 1 (mod P) : y not a power of 2}. This set is periodic with bounded gaps, up to the negligible powers
       of 2.
   - Case B: infinitely many occurrences of powers of 2. This is the analogue of "class 1 recurs" in the odd
     world, and it should itself give renewal, but I have no proof of that.
2. *Multiplicity recursion.* Even in Case A, both the run bound and the rank lemma give
   m(x) <= J(C + sum_{y | 2x, y ≠ x} m(y)). The right side contains m(2x) (and m(2^i u) for i <= a+1).
   - Within one core family {2^i u : i <= log2 N} this is a cyclic linear system. Solving it costs a factor
     (J+1)^{log2 N} = N^{log2(J+1)}, which destroys both the weighted moments (prior route) and the Theorem A bound
     (our route). This is notes/06's observation.
   - Merging the family into one "word" removes the cycle but changes the counter: the merged class's counter
     counts the whole family, while the real successor counts only i <= v_2(x) + 1. The rank lemma for the merged
     counter then bounds the wrong quantity.
**Status:** open. Truth is strongly supported. The obstruction is exactly the non-well-founded 2-adic slack. A proof
probably needs either the Case-B renewal or an argument showing that the upper members 2^i u, i > v_2(x) + 1, are
irrelevant to the forbidden ranks.

## 16. Boolean lattice (bits) and gcd > 1: status

- **bits** (a(j) R a(n) iff the binary digits of a(j) - 1 are a subset of those of a(n) - 1). Measured to 1e7:
  - mex = 33,813, 82,924, 153,879 at 2e6, 5e6, 1e7; max ~ 0.87n;
  - renewal value 3 = the atom {1}, with occ(3) = 15, 17, 18, 19 at 1e5, 2e6, 5e6, 1e7. It grows like log2(mex): the
    atoms 2^k + 1 are hit once the frontier passes them.
  "Every integer occurs" is consistent with the data but rests on hitting the exponentially sparse atoms 2^k + 1.
  Known [proved]: the atoms behave like primes (Lemma 1.2 type equivalences hold).
  Neither method applies:
  - down-sets reach size v (popcount ~ log2 v), so (R1) fails and Theorem E is unavailable;
  - the prior route's weight solving the recursion is v^{Θ(log log v)}, so the moments diverge (notes/06);
  - the forbidden sets (masks avoiding a finite bit set) DO have positive lower density on initial segments.
  Open; true by data.
- **gcd > 1** (a(j) R a(n) iff gcd(a(j), a(n)) > 1). Measured to 1e7:
  - mex = 8,256, 16,483, 26,624 at 2e6, 5e6, 1e7;
  - max ~ 0.8n, so the sequence is bimodal;
  - renewal value 3 = 2.85% of terms; 1 and 0 occur twice each.
  The count is over the infinite set {y : gcd(x, y) > 1}, not a down-set: it is the union over p | x of the
  multiples of p. A new prime p outputs 1, which forces 0 and then a near-maximal value, so new primes are
  self-limiting.
  Neither method applies. Open; mex grows like N^{0.7} and "every integer occurs" is consistent with the data.

## 17. Referee report on 04 §31.7–31.8 (Theorems H', H''), and Theorem D-eff2

Referee: notes/05, independently of notes/06. **Verdict: both CORRECT**, modulo the standard
sieve input (FL), which I also checked.

**(FL)** For T >= 2 and every interval I of length H >= T^{u_0}: #{m in I : no prime factor <= T} >= c_0 H/log T.
- This is the Fundamental Lemma (Friedlander–Iwaniec, Cor. 6.10; Halberstam–Richert, Thm 2.5) with level
  D = H^{1/2} and sifting parameter s = log D/log T >= u_0/2.
- It gives S(I, T) = H·V(T)(1 + O(e^{-s})) + O(D), with remainder sum <= D since |r_d| <= 1 for intervals.
- V(T) >> 1/log T by Mertens, and D = H^{1/2} <= H T^{-u_0/2} = o(H/log T).
- Uniform in the position of I. OK.

**H'(i)–(v).**
- (i) is Theorem H(i): the minimal seen divisor w of F(t) has F(t_w + 1) = 3 with t_w + 1 <= t + 1 <= N + 1, so
  t_w + 1 <= T and w <= T.
- (ii) Own visits at t in (T, N-1] output F(t+1) at a time in (T+1, N], inside the confined range. J_v is one
  interval of length h + P (1 does not occur after time 1), so (FL) applies whatever its position.
  h <= (log T/c_0 - 1)P <= κP.
- (iii) Induction on v.
- (iv) occ_n(d) <= occ_T(d) + h(d) for n <= N - 1.
- (v) Plus one for time N.
- Corollary 31.7a: Theorem F's times n in (T_F, N] with T_F >= T + 1, minus n = N, give distinct successor times in
  (T+1, N]. log2 of the count bound is O(log T·log log T + (log log N)^3). OK.
- 31.7b: from a_{i+1} <= C a_i log a_i, log a_i grows like i log i. OK.

**H'' — answers to the project's questions.**
- (i) *Correspondence.* Each window term's minimal seen divisor w is either <= T (first occurrence followed by a 3
  at time <= T) or "new": its first occurrence t_w has t_w + 1 a 3-time in (T, N+1].
  - w ↦ t_w + 1 is injective, so there are <= s new minimal values.
  - Nothing else is needed: the confinement conclusion is "every window term has a prime factor <= T or a prime
    factor in Pnew (the prime factors > T of the new minimal values)".
  - New minimal values need NOT be T-rough or > T. (X_f(T) is tiny, so small unseen primes can be new minimal
    values.) But a w with a prime factor <= T already gives the term a prime factor <= T, so the text's restriction
    of Pnew to factors > T is exactly right.
- (ii) *Third case?* No. The dichotomy t_w + 1 <= T versus t_w + 1 in (T, N+1] is exhaustive, since t_w <= t <= N.
  If the term is itself a minimal first occurrence, then w = F(t) and t_w = t; its 3 is at t + 1 <= N + 1, so it is
  in the list. A T-rough term coprime to all new w is therefore impossible.
- (iii) *Boundaries.*
  - 3s in (T, N+1]; terms confined at times in (T, N]; h counted on (T, N-1], whose successors lie in (T+1, N].
    Consistent.
  - #Pnew <= s·log2(N+1) and sum_{Pnew} 1/p <= s log2(N+1)/T <= c/log T. The +1 per prime costs
    #Pnew <= cT/log T <= H T^{-u_0} c/log T for H >= T^{u_0+1}.
  - So #free >= (c_0 - 2c - o(1)) H/log T >= (c_0/2) H/log T for c <= c_0/8.
  - The free set is a fixed set, given the hypothetical bound on the number of 3s, and window terms avoid it. OK.
- (iv) *κ ≈ log T > 1.* No weighted sum is used. (iii) is the direct induction h(v) <= H_0 sum_t κ^t f_t(v), applied
  only to values v <= V with Omega(v) <= log2 V. The resulting count V·H_0·L(κL)^L has log2 = O(log V·log(κ log V)),
  which is what Ψ(T) = T^{C log log T} absorbs. OK.
- Corollary 31.8a: with T = exp(log n/(C log log n)), s = cT/(log T log2 n) = n^{(1-o(1))/(C log log n)}, and
  X_f(n) >= m3(n-1) + 3. OK.
- Numerical check of the unconditional core of (i) (`compute/variants/test_H.py`, N = 1e5): for 29,946 (t, w)
  pairs, the minimal seen divisor's first occurrence is followed by 3. 0 violations.

**Theorem D-eff2** [own; conditional on H'' (i.e. on FL); refereed CORRECT by notes/06 (notes/06 Part 11.1) after a count fix in step 3]. For every v >= 4,
  occ_N(v) <<_v N (log log N)^{v-2} / log N.
*Proof.*
1. By 31.8a every integer k occurs by time k^{C log log k}. Take z = exp(log N/(2C log log N)); then all of [2, z]
   have occurred by n_z <= N^{1/2+o(1)}.
2. As in Theorem D, each predecessor x > z of v at a time > n_z is divisible by at most v - 3 primes <= z, and these
   x are distinct. So occ_N(v) <= n_z + z + 2 + #{x <= N+1 : ω_z(x) <= v-3}, where ω_z counts the distinct primes
   <= z dividing x.
3. Sieve count. Write x = s·r with s the z-smooth part (at most v - 3 prime factors) and r z-rough.
   - If N/s >= z, use Φ(X, z) << X/log z (Brun–Selberg upper bound, uniform for X >= z):
     sum_s Φ(N/s, z) << (N/log z)·sum_{|S| <= v-3, S ⊂ primes <= z} prod_{p in S} 1/(p-1) << N (log log z + C)^{v-3}/log z.
   - If N/s < z, then r < z. A z-rough r < z must be r = 1, so x = s is itself z-smooth with at most v - 3 distinct
     prime factors. There are at most (π(z)·log2 N)^{v-3} = N^{o(1)} such x. (Count corrected per notes/06's referee report, notes/06 Part 11.1; the earlier "z (log N)^{v-3}" was a loose overcount.)
4. With log z ≍ log N/log log N this gives N (log log N)^{v-2}/log N. ∎
This is within a factor (log log N)^{v-2} of D3' (v = 3), and a huge improvement on D-eff (log* rate). The truth is
believed to be ~N/(log N)^4.

## 18. Referee report on 04 §31.6 (Theorem U), and its relation to D-eff2

**Lemma U1: CORRECT.**
- The predecessors of the occurrences of v are pairwise distinct (pair injectivity).
- Counters are nondecreasing and c_{t_x}(x) = 3 + Q_first(x) at the first occurrence (k = 1). So the predecessor x
  satisfies 3 + Q_first(x) <= v, with t_x <= t <= N - 1. The "+3" absorbs the times <= 2.
- For v = 3: every x with Q_first(x) = 0 outputs exactly 3 at its first occurrence, so occ_N(3) = P_N(0) + O(1).
  This is the identity behind D3'.

**Lemma U2: CORRECT.**
- If t >= T_y, the new value x satisfies x >= X_f(t) > y.
- Every divisor d of x in [2, y] is < x and occurred before t, because [1, y] ⊂ F(0..T_y - 1).
- Hence Q_first(x) >= #{p <= y : p | x}.

**Theorem U: CORRECT as a statement for small y, with one error term to fix. The extended range needs D-eff2's
count.**
1. **Error term.** The set {x : at most B primes < y divide x} is periodic mod Π_y = prod_{p<y} p, so the counting
   error is <= Π_y (one incomplete period). The written 2^{π(y)} is not justified: inclusion–exclusion gives
   2^{π(y)} per pattern S, times the number of patterns. This is harmless where y <= log N.
2. **Range.** The remark "after §31.8' the range is 3 <= v <= c log log N/log log log N, rate N(log N)^{-1+o(1)},
   y ≈ N^{c/log log N}" CANNOT use the periodic count: Π_y = e^{(1+o(1))y} is astronomically larger than N for such
   y. It needs the sieve count of D-eff2 (§17, step 3):
     #{x <= X : at most B primes <= y divide x} << X·sum_{j<=B} (log log y + C)^j / j! / log y + (π(y) log2 X)^B,
   valid uniformly for y <= X^{1/2}. This uses the smooth-part decomposition and Φ(X/s, y) << (X/s)/log y.
   - The second term counts the y-smooth x with at most B distinct prime factors (a y-rough cofactor below y must
     be 1). With B <= c' log log N/log log log N and log y ≍ log N/log log N it is
     (π(y) log2 N)^B = exp(B·(log y + O(log log N))) = exp(O(c' log N/log log log N)) = N^{o(1)}.
     The main term is N (log N)^{-1+c'+o(1)}.
   - So the rate is N(log N)^{-1+o(1)} for B = o(log log N/log log log N), and N(log N)^{-1+c'+o(1)} at
     B = c' log log N/log log log N.
   With this replacement the extended-range claim is correct.
3. **Consistency with D-eff2.** Theorem U and D-eff2 use the same predecessors (U1 is my Theorem D step 2 written
   via Q_first), the same frontier input (31.8a: T_y <= y^{C log log y}), and the same sieve count. For fixed v
   (B = v - 3) and log y ≍ log N/log log N, U's bound reads
   N (log log y + C)^{v-3}/log y ≍ N (log log N)^{v-2}/log N, which is exactly D-eff2. The ranges agree: D-eff2 is
   the fixed-v case and U the uniform-in-v case. The exponents agree. ∎
**Verdict:** U1, U2 CORRECT. Theorem U: correct after (1) replacing 2^{π(y)} by Π_y, or by the sieve count, and
(2) stating that the post-§31.8' range uses the sieve count (from §17) instead of the periodic count.

### 15.1 Gap (a) of a(j) | 2a(n): mechanism and reduction [measured <= 3e5; proved where marked]

Data (`compute/variants/a2b_study.py`, N = 3e5):
- **How 4 is produced.** All 1,366 occurrences of 4 are preceded by a first occurrence. 1,365 of these are odd; the
  exception is the initial 4.
- **The powers of 2 recur persistently.** occ(4), occ(8), occ(16), occ(32), occ(64) = 1,366, 851, 568, 361, 213, and
  the last occurrences are all close to N. 2^9..2^13 also keep appearing. In total the powers >= 4 occur 3,822
  times. So the true regime is Case B (powers of 2 infinitely often), with 4 recurring.
- **New minimal odd cores.** By the 2-adic exponent a of their first appearance x = 2^a u: a = 0 in 1,365 cases
  (output exactly 4), and a = 1 in only 5 cases (outputs 153, 194, 592, 627, 724). There are none with a >= 2.

Structure [proved]:
- **The powers of 2 form a sub-odometer:** count(2^i) = 3 + sum_{j=2}^{i+1} occ(2^j). It is a chain with one step of
  slack.
- **New minimal cores.** The first appearance of a new minimal core u at x = 2^a u outputs 4 + S_a(t), with
  S_a = sum_{2<=b<=a+1} occ(2^b). Only a = 0 gives the fixed renewal value 4.
- **"Some value recurs" does not by itself give "4 recurs".** A new odd prime p outputs 4 only if 2p has not
  appeared before p. So the right target is to refute NoRec: some value recurs, hence every large integer appears.

Reduction of gap (a), in the H''-style formulation:
- Under "few renewals in the window (T, N+1]", the confinement argument needs the number of ALL new minimal cores
  in the window to be <= cT/log T. Each excludes the multiples of a T-rough core (density loss <= 1/T).
- The a = 0 cores are counted by the 4s (one 4 each, injectively).
- The a >= 1 cores output 4 + S_a(t). These are values in [5, 4 + Z], where Z = #powers-of-2 occurrences. They are
  not tied to a fixed value, so a window count of 4s does not bound them.
- The data say they are extremely rare (5 versus 1,365). The reason is frontier geometry: a new core u first
  appearing as 2u needs a landing at 2u >= 2X_f with u unseen, while new primes land just above X_f.
**Status:** gap (a) reduces to the following statement. In a window with few 4s, at most O(T/log T) new minimal
cores first appear at an even number. This is a frontier/landing statement of the same kind as REPORT §6 problem 5.
It is not proved; the data support it overwhelmingly. The case distinction A/B is then unnecessary: H''-style
counting needs only this bound plus the 4-count.

### 15.2 Counting the even-first cores by their outputs: data and why it does not close [measured <= 1e6]

`compute/variants/a2b_even.py`, N = 1e6: there are 3,182 odd-first and 13 even-first new minimal cores (0.41%).
- All 13 have a = 1, with x = 2p and p a new prime.
- Each output is exactly 4 + occ_t(4), as the formula predicts: S_1 = occ(4). Equivalently, y = count_t(2) + 1, a
  fresh reading of the powers-of-2 sub-odometer.
- The outputs are 153, 194, 592, 627, 724, 1563, 2198, 2267, 2583, 2597, 2789, 2825, 3126. They are ORDINARY values
  that recur heavily afterwards: 275, 179, 51, 63, 45, 52, 38, 37, 22, 32, 20, 10, 2 later occurrences up to 1e6.
Consequences for the project's plan:
- **Counting by outputs** gives #(a = 1 events in a window with r fours) <= sum over the r + 1 values y = 4 + m, ..., 4 + m + r
  of their window occurrences. This is correct, but the values y ≈ occ_T(4) are moderately small and frequent: each
  has window multiplicity in the hundreds in the data. Nothing available before confinement bounds them by
  o(T/(r log T)).
  - Pair injectivity gives one occurrence per predecessor, and the predecessors are unconstrained.
  - D-type bounds need the whole theorem (they use small-integer occurrence, i.e. renewal).
  So the plan would need a per-value multiplicity bound inside a 4-sparse window, which is circular.
- **Within one 4-free stretch** every a = 1 event outputs the SAME value y = 4 + m. So the number of a = 1 events
  in that stretch is <= the number of occurrences of y there, and those have pairwise distinct predecessors with
  count = y. This is a clean reformulation, but it hits the same circularity.
- **The "absorb" alternative** fails. The avoided set must exclude the multiples of every new core whose first
  appearance lies in the window. For even-first cores that appearance is not tied to any fixed or counted output,
  so redefining minimality does not remove them.
- **a >= 2** would output 4 + occ(4) + occ(8) + ... + occ(2^{a+1}), readings of the sub-odometer at higher
  levels. None occur up to 1e6.
**Status:** gap (a) remains open. What it needs is a landing/frontier statement: few even-first cores, i.e.
landings at 2p with p unseen are rare compared with landings at new odd values. It cannot be obtained by counting
outputs, because the even-first outputs are ordinary frequent values. The data are unambiguous that the world is
true and that such events are rare (13 out of 3,195).
