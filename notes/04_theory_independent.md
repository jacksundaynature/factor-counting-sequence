> Public-export note: these are working notes written by AI instances. "Refereed" in them means checked by
> a second AI instance, not by a human referee. The top-level README gives the current status of each result.

# 04 — Independent theory (second theorist)

**PROMINENT: Meta-verdict 9.2 — no bound of the form m(v) <= kappa (P(v) + C), for any kappa > 0, can
close the problem (worst case = weighted ordered factorizations, abscissa > 1, Hille). A proof must
use the order of visits / predecessor side.**

## 0. CONSOLIDATED LIST OF RIGOROUS STATEMENTS (04 and 03), with dependencies
Labels: [04 x.y] = this file, [03 x.y] = notes/03_theory.md. "CF" = some positive integer never
appears (= NOT-H2 of 03). All proofs are complete in the cited place; I re-checked every 03 item
listed here line by line. Flag: [03 1.7] cites "R1 (H1 proved)" from an external source for
H2 => main; the self-contained route is [04 2.4] (successors of 3 are 3,4,5,...), use that one.

Unconditional
 U1 [03 1.1] F(0)=F(1)=1, F(2)=2, F(n)>=3 for n>=3; 1 occurs twice, 2 once.
 U2 [03 1.2] F(n) <= n+1.
 U3 [03 1.3] F(n+1) = 2 + sum_{d | F(n), d>1} occ_n(d) for n>=1.            (dep: def)
 U4 [03 1.4] F(n+1) = 2 + k + Q_n(v) at the k-th occurrence of v (n>=2).     (dep: U1,U3)
 U5 [03 1.5]=[04 2.1] counters move in unit steps; successors of a value strictly increase;
    gap formula s_{i+1}-s_i = 1 + #proper-divisor (>1) occurrences in between.  (dep: U3)
 U6 [03 1.6]=[04 2.2] freeze lemma / runs of consecutive successors.          (dep: U5)
 U7 [03 3.1]=[04 2.3] pair injectivity; D(N) >= sqrt(N); max_{n<=N} F(n) >= sqrt N. (dep: U5)
 U8 [04 2.4]/[03 1.7] equivalences: all integers appear <=> 3 recurs <=> some value recurs
    <=> infinitely many minimal values <=> liminf F < inf.                   (dep: U4,U6)
 U9 [03 3.2] F is not eventually nondecreasing.                               (dep: U3)
 U10 [03 3.3] liminf F(n)/n^alpha = 0 for alpha > (sqrt7-1)/2.                (dep: U3,U5,U7)
 U12 [04 10.1-10.3] frontier lemma; exact identity m_N(4) - m_N(3) = E11_N - U_N; characterisation
    of (1,1)-events (w = d^2, or w = d u with all prime factors of u >= X_f(n)).   (dep: U4)
 U13 [04 10.5] producer sets Prod_n(w) = {v : c_n(v) < w} shrink in n.           (dep: U5)
 U14 [04 16.2] successor-sum inequalities: sum_{n<=N} log F(n) >= sum_v sum_{i<=m'(v)} log(i+2),
    S(N) <= 2.5 + sum_v sum_{i<=m'(v)} 1/max(i+2, s_1(v)+i-1).                       (dep: U5)
 U15 [04 16.4] atom decomposition: m_N(4) = T2prim_N + E11_N exactly (T2prim = primitive values with a
    clean second occurrence = primes seen >= 2 times when all primitive values are prime). (dep: U4, U12)
 U11 [04 8.1] counter-visit identity: for every v, each integer x in (2, M(v)] is reached by
    the counter of v exactly once, at an occurrence of a divisor d>1 of v; if d = v then x is
    a value. Hence #{x in (2,M(v)] : x not a value} <= P(v).                   (dep: U5)
Under CF
 C1 [03 1.7/1.8] all multiplicities finite, F -> inf; tail-minimum chain m_i, tau_i.  (dep: U8)
 C2 [03 2.1] poverty lemma; [03 2.2] height theorem (S-height(F(n)) -> inf).          (dep: U4,C1)
 C3 [04 3.1] M finite, P = prod of primes of M; every value >= 2 shares a prime with P. (dep: U8)
 C4 [04 3.2] Jacobsthal run bound: runs of consecutive successors have length < j(P). (dep: U6,C3)
 C5 [04 3.3/3.4] m(v) <= J(1 + P(v)), J = j(P)-1; m <= h (weighted ordered factorizations).
 C6 [04 Thm A] F(n+1) <= 3(2JW)^{W+1}, W = Omega(F(n)); Cor B: conjecture <=> liminf Omega(F(n))<inf.
 C7 [04 3.5] frozen values v in [m_i,2m_i) occur <= J times after tau_{i-1}.          (dep: C1,C4)
 C8 [04 8.2] density bound: P(v) >= delta (M(v)-2) - 2^{omega(P)}, delta = phi(P)/P; hence
    m(v) <= (1/delta - 1) P(v) + 2^{omega(P)}/delta (improves C5: J -> P/phi(P) - 1). (dep: U11,C3)
 C9 [04 8.3] prime towers: M(p^a) <= C delta^{-a}; for primes p > P/phi(P) this gives
    m(p^a) <= C (p^a)^theta with theta = log(P/phi P)/log p < 1.                     (dep: C8)
 Implications (conditional theorems)
 I1 [04 6.2] if m(v) <= C v^theta (theta<1) for all v under CF, contradiction.
 I2 [04 6.3] sub-doubling along divisibility => conjecture.
 I3 [04 14.1] conjecture <=> S(N) <= phi(X_f(N)) for some phi (S = sum 1/F(j)).
 I4 [04 18.6] conjecture <=> for every finite set Q of primes some term > 1 is coprime to Q.
 Models
 R1 [04 19.3] THEOREM: in the randomized-bulk model R(T0,eps) every integer occurs a.s.


Written before reading notes/01_leads.md and notes/03_theory.md (only README and an early internal note read).
Experiments: compute/t2/ (look1-3.py, mono.py, newvals.py, dom.c, seedsim.c).

Notation. F(0)=F(1)=1, F(n+1) = c_n(F(n)), where c_n(d) = sum_{e | d} occ_n(e) and
occ_n(e) = #{j <= n : F(j) = e}. m_N(v) = occ_N(v), m(v) = lim m_N(v) in [0, inf].
A value is an integer occurring in F. For a value v with occurrences n_1 < n_2 < ..., the
successors of v are s_i = F(n_i + 1). D(N) = number of distinct values among F(0..N).
"Counterfactual" (CF) = not every positive integer appears.

## 1. Observed fine structure (data up to 1e8, compute/data)

1.1 1 occurs twice, 2 once, all later terms are >= 3. After the k-th 3 comes k+2; after the
    k-th 4 comes k+3 (only divisors 1,1,2,4 are values); after the k-th occurrence of a prime p
    comes k+2. So 3, 4 and every prime are "pure counters": their successors are consecutive.
1.2 3 is always the most frequent value (for n >= 125; 11 early exceptions), m(4)/m(3) ~ 0.84
    stably (N = 1e3..1e8). m_N(3) = 36, 149, 688, 3441, 18679, 107925 at N = 1e3..1e8 (~N^0.76).
1.3 Multiplicity is essentially decreasing in the value: at N=1e6 every integer <= 10^4 occurs,
    mean multiplicity ~1125 on [10,100), 178 on [100,1e3), 67 on [1e3,1e4), 5 on [1e4,1e5).
1.4 D(N) ~ N^0.77, max F ~ N^0.81 (exponents creeping up slowly).
1.5 NEW VALUES ARE ARITHMETICALLY GENERIC: the number of primes among the first occurrences up to
    N equals sum_{new v} 1/ln v to within 0.1% at N = 1e7, 1e8 (18679 vs 18699; 107925 vs 107999);
    half of the new values are odd; Omega(F(n)) is distributed like Omega of random integers
    (primes 13.7% of terms in [5e5,1e6]).
1.6 Records are produced by highly composite predecessors (10080, 15120, 27720, ...). New primes
    are produced by repeated occurrences of very composite v (e.g. 7452 at its 36th occurrence):
    the successor counter of v climbs and lands on a prime.
1.7 Cascades: after a 3 the next term is m(3)+2 (an old value), then a short chain; the next 3
    comes when the chain lands on a new prime. Gaps between 3s: median 188, mean 291, max 2698 at
    N = 1e6 — no long-range epoch structure visible beyond this renewal at each 3.
1.8 Divisibility monotonicity (data): for 28959 non-minimal values at N=1e6, m(v) <= max over
    proper divisor values e >= 3 of m(e), except v = 4 and v = 2p for p > ~600 (2 is "dead"), with
    ratio <= 1.6. (Statement 6.3 shows why such an inequality would suffice.)
1.9 Seed-universality (seedsim.c): starting from very different prefixes (each of 2..200 thirty
    times; each prime < 60 two hundred times) the count of primitive first occurrences at N=1e6
    is 3250, 3298 vs 3441 for the true sequence. Multiplying every count by 2 gives an isomorphic
    copy (values 2F); the right notion is "minimal value", not "prime".

## 2. Unconditional facts (complete proofs)

2.1 (Monotone counters.) For every d and n, c_{n+1}(d) - c_n(d) = [F(n+1) | d] in {0,1}.
    Hence s_1 < s_2 < ... for every value v, and
       s_{i+1} - s_i = 1 + #{ t in (n_i, n_{i+1}) : F(t) is a divisor of v with 1 < F(t) < v }.
    Proof: c is a sum of occurrence counts over divisors; between n_i and n_{i+1} the only
    increments come from divisor occurrences; the occurrence n_{i+1} itself adds 1; F(t) = 1
    only for t <= 1.
2.2 (Run lemma.) If no proper divisor >1 of v occurs between n_i and n_{i+r}, then
    s_i, ..., s_{i+r} are r+1 consecutive integers, all values. (Immediate from 2.1.)
2.3 (Pair injectivity.) The pairs (F(n), F(n+1)), n >= 0, are pairwise distinct. So
    m_N(w) <= D(N) for all w and N+1 <= D(N)^2, i.e. D(N) >= sqrt(N+1); also
    max_{n<=N} F(n) >= max(D(N), N/D(N)) >= sqrt(N). (s_k >= k+2 since c counts the two 1s.)
2.4 (Reductions, as in an early internal note.) The following are equivalent: (a) every integer
    appears; (b) 3 occurs infinitely often; (c) some value occurs infinitely often; (d) there are
    infinitely many minimal values (values with no proper divisor > 1 that is a value);
    (e) liminf F(n) < inf.
    Proof sketch: (b)=>(a) by 1.1 (successors of 3 are 3,4,5,...); (c)=>(b): take v occurring
    infinitely often and divisibility-minimal among such; eventually its proper divisors stop,
    so by 2.2 its successors eventually run through all large integers, giving infinitely many
    new primes, each followed by 3; (d)=>(b): each minimal value's first occurrence is followed
    by 3 (count = 1 + 1 + itself); (a)=>(d) since every prime is a minimal value;
    (e)<=>(c) pigeonhole.

## 3. Structure forced by the counterfactual (complete proofs)

Assume CF. By 2.4: every value has finite multiplicity, F(n) -> inf, and the set M of minimal
values is finite. Let Q be the (finite) set of primes dividing some element of M, P = prod Q,
and j = j(P) the Jacobsthal function (every j consecutive integers contain one coprime to P).

3.1 Every value v >= 2 has gcd(v, P) > 1.
    Proof: a divisibility-minimal element e of {value divisors of v that are > 1} is in M
    (a value e' with 1 < e' | e would divide v), and e | v, e | P^k.
3.2 Every maximal run in 2.2 has length (number of consecutive successors) <= j - 1.
    Proof: j consecutive successors >= 3 would contain x >= 3 coprime to P; x is a value,
    contradicting 3.1.
3.3 m(v) <= J (1 + sum_{e | v, 1<e<v} m(e)) with J = j - 1, for every v >= 2.
    Proof: the m(v)-1 gaps contain at most S = sum_{proper e} m(e) gaps > 1 (2.1), so the
    successors split into at most S+1 runs of length <= J (3.2).
    In particular: every element of M has m <= J; once all proper divisors of v have stopped
    occurring, v occurs at most J more times; m(q r) <= J(1+J) for q in M and r a prime with
    r not dividing P.
3.4 Let h(v) = sum_{t>=1} J^t f_t(v), f_t(v) = number of ordered factorizations of v into t
    factors >= 2. Then h(v) = J(1 + sum_{1<e<v, e|v} h(e)), so m(v) <= h(v) by induction on v,
    and h(v) <= Omega(v) (J Omega(v))^{Omega(v)} (use f_t(v) <= t^{Omega(v)}, f_t = 0 for
    t > Omega(v)).

### THEOREM A. Under CF there is a constant J such that for all n >= 2
        F(n+1) <= 3 (2 J W)^{W+1},     W = Omega(F(n)).
    Consequently Omega(F(n)) -> infinity, and in fact
        Omega(F(n)) log Omega(F(n)) >= (1 - o(1)) log F(n+1).
    Proof: F(n+1) = 2 + sum_{d | F(n), d > 1} m_n(d) <= 2 + tau(F(n)) max_{d|F(n)} h(d)
    <= 2 + 2^W W (J W)^W. Since F(n) -> inf under CF, F(n+1) -> inf, forcing W -> inf.

### COROLLARY B (new equivalent form). Every positive integer appears
        <=>  liminf_n Omega(F(n)) < infinity
        <=>  for some K, infinitely many terms have at most K prime factors (with multiplicity)
        <=>  for some K, infinitely many terms have tau(F(n)) <= K.
    (=> : 3 recurs. <= : Theorem A.) Note: K = 1 is the classical "infinitely many prime terms";
    K = 2 is already not reducible by the first-occurrence trick (a semiprime pq has count
    2 + occ(p) + occ(q) + 1 at its first occurrence, not 3).
    Quantitative form: every integer appears <=> limsup_n log F(n+1) / (W_n log(W_n+2)) = inf.

## 4. Identities (step 4)
4.1 Dirichlet form: sum_d c_N(d) d^{-s} = zeta(s) * sum_{j<=N} F(j)^{-s}; the recurrence reads
    "F(N+1) = coefficient of F(N)^{-s} in zeta(s) O_N(s)". The exponent is the coefficient, so no
    closed functional equation results; I found no conserved quantity.
4.2 sum_{n<N} F(n+1) = sum_{j<N} #{ n in [j,N) : F(j) | F(n) } >= 2N + sum_v binom(m_N(v)+1, 2)
    >= N^2 / (2 D(N)). With F <= max this re-proves max * D >= N/2 (2.3), nothing stronger.

## 5. Fake models / what a proof must use (step 5)
5.1 The dynamics has no free parameter; relaxations: seeds (1.9) do not change the behaviour, so
    a proof cannot rely on fine initial arithmetic. Scaling all counts by k is isomorphic.
5.2 The arguments of Section 3 use exactly two inputs: (i) counters move in unit steps (2.1),
    (ii) the complement of the multiples of a finite set is syndetic (Jacobsthal). An abstract
    model in which counts are only constrained to "multiples of a finite set M" (no unit-step
    sampling) admits CF trajectories trivially; so a proof must exploit that successors of a
    value are a unit-step walk sampled at the value's own occurrences, and must defeat the
    "jumps" caused by proper-divisor occurrences.
5.3 Heuristic (labelled): by 1.5, new values behave like random integers of their size; with
    D(N) >= sqrt N (2.3) this predicts >= sqrt(N)/log N new primes, hence 3 recurs. The gap to a
    proof is exactly an arithmetic-independence statement for the new values.

## 6. Core obstruction and attacks
6.1 CF needs every term eventually to have many prime factors (Thm A) and to share a prime with
    the fixed P (3.1), while all successor runs have length < j(P) (3.2). Nothing in the counting
    rule forbids this, unless the bound 3.4 can be sharpened.
6.2 The bound h(v) is Omega^Omega because 3.3 sums over ALL proper divisors. If one could show
    m(v) <= C^{Omega(v)} (or any m(v) <= C v^theta with theta < 1) under CF, then F(n+1) <=
    tau(F(n)) C F(n)^theta < F(n) eventually, F bounded, contradiction.
6.3 Sufficient "dominance" condition (rigorous implication): if there are delta < 1 and C with
    m_N(v) <= (1+delta) max(C, max{ m_N(e) : e | v, 3 <= e < v, e value }) for all N and all
    v having a proper divisor value >= 3, then every integer appears. Proof: under CF the
    remaining v (proper divisor values within {2}) have m(v) <= J(1+m(2)) = 2J by 3.3; set
    B = max(C, 2J); along chains of value divisors (length <= log2 v) m(v) <= B (1+delta)^{log2 v}
    = B v^{log2(1+delta)}, exponent < 1; then 6.2. Data (1.8): holds with 1+delta = 1.6 except at 2p, 4,
    which are "minimal" once 2 is discounted.

6.4 The two routes are blocked by opposite extremes of the bound h (3.4), which is sharp for the
    recursion 3.3 alone:
    * prime-power towers: h(2^a) = J (1+J)^{a-1} = v^{log2(1+J)}/const with log2(1+J) >= 1, so the
      route "m(v) <= C v^theta, theta < 1" (6.2) cannot come from 3.3 alone: one must show that
      under CF values with a large smooth part (Q-part) do not have tower-like multiplicities;
    * squarefree v with k primes: h ~ J^k k!/(c^k) (ordered Bell numbers), so the route
      "Omega(F(n)) >= c log F(n+1)" fails there; but for squarefree v, h(v) <= v^{1+o(1)} as
      k -> inf (v >= product of k primes ~ e^{k log k}), so these are NOT dangerous for 6.2.
    So the sharpest target is: under CF, bound m(v) for v with a large Q-smooth part (e.g. show
    that the multiplicity of p^a v' grows at most like C^a with C < 2 along a).
3.5 (Combination with 03 Prop 1.8.) Under CF, with the tail minima m_i: for i large and every
    v in [m_i, 2 m_i), v occurs at most J times after tau_{i-1} (its late successors form ONE run,
    by 03 Lemma 1.6 and 3.2). Hence after tau_{i-1} at most J m_i terms lie in [m_i, 2 m_i), and
    m(v) <= J + occ_{T_v}(v) where T_v is the last time a term <= v/2 occurs.

## 7. Comparison with notes/01_leads.md and notes/03_theory.md (read after Sections 1-6)
7.1 Agreements: 2.1/2.2 = Freeze Lemma 1.6; 2.3 = Prop 3.1 (sqrt N distinct values);
    2.4 = Prop 1.7; Cor B (qualitative part) = Height Theorem 2.2 of 03 (Omega(F(n)) -> inf
    under NOT-H2), proved there via the Poverty Lemma without Jacobsthal.
7.2 New here relative to 03:
    (a) the Jacobsthal run bound 3.2 (under CF every run of consecutive successors has length
        < j(P), P = product of the primes of the finitely many minimal values) — this is an
        UPPER bound on frozen runs, complementing 03's dead end "nothing forces r_v numerous";
    (b) the multiplicity recursion 3.3/3.4, m(v) <= J(1 + sum_{proper e} m(e)), m <= h;
    (c) Theorem A: the RATE Omega(F(n)) log Omega(F(n)) >= (1-o(1)) log F(n+1) that 03 §5 says
        the height theorem lacks. Caveat (mine): integers <= X with Omega >= c log X / loglog X
        are still X^{1-o(1)} in number, so this rate alone does not contradict the sqrt N
        distinct values; it would bite if improved to Omega(F(n)) >= c log F(n+1) (needs
        m(v) <= C^{Omega(v)} instead of Omega^Omega — the squarefree/Fubini case is the problem
        for that route; see 6.4 for the opposite obstacle on the v^theta route);
    (d) dominance reduction 6.3 and the data 1.2 (3 is always the most frequent value), 1.5
        (new values are prime with probability 1/ln v to 0.1%), 1.9 (seed universality).
7.3 Disagreement: none found; 03's Prop 3.3 (liminf F/n^alpha = 0, alpha > 0.823) is a result I
    did not have.

## 8. Second phase: the tower target (angles (a)-(c))

8.1 (Counter-visit identity, unconditional.) Fix v and let M(v) = sum_{d|v} m(d) (possibly inf),
    P(v) = sum_{d|v, 1<d<v} m(d). For n >= 1 the counter c_n(v) starts at c_1(v) = 2 and by U5
    increases by exactly 1 at each time t >= 2 with F(t) | v. So every integer x with
    2 < x <= M(v) equals c_t(v) for exactly one such t. If F(t) = v then x = c_t(v) = F(t+1) is a
    value. Hence: every non-value x in (2, M(v)] is "paid for" by one occurrence of a proper
    divisor (>1) of v, and #{non-values in (2, M(v)]} <= P(v). (The unconditional content is
    just m(v) <= #values in (2,M(v)]; it becomes strong when non-values have positive density.)
8.2 (Density bound under CF.) By C3 every integer coprime to P is a non-value (except 1). The
    number of integers coprime to P in an interval of length X is >= delta X - 2^{omega(P)},
    delta = phi(P)/P. With A(v) = M(v) - 2 = m(v) + P(v):
        P(v) >= delta A(v) - E,   E = 2^{omega(P)},
    i.e. A(v) <= (P(v) + E)/delta and m(v) <= (1/delta - 1) P(v) + E/delta.
    This replaces the Jacobsthal factor J = j(P) - 1 of C5 by 1/delta - 1 = P/phi(P) - 1
    (P/phi(P) ~ e^gamma log log P, versus j(P) >= c log P).
8.3 (Prime towers under CF.) For a prime p, the proper divisors >1 of p^a are p^c, c<a, so with
    T_a = A(p^a): T_a <= (T_{a-1} + E)/delta, T_0 = 0, giving T_a <= E (delta^{-a} - 1)/(1-delta)
    <= C delta^{-a}. Hence m(p^a) <= C (p^a)^{theta_p}, theta_p = log(1/delta)/log p, and
    theta_p < 1 for every prime p > P/phi(P). Towers over large primes are harmless; only primes
    p <= P/phi(P) (= O(log log P)) can carry superlinear tower multiplicities.
8.4 (Sharpness; definite verdict on angles (b),(c).) Tower word model (compute/t2/tower.py):
    letters a = 1..A stand for p^a; placing a adds 1 to o_a and requires that the successor
    2 + o_1 + ... + o_a is NOT coprime to P (this is all that C3 + U5 say inside a tower).
    Exhaustive search of all reachable states:
       P = 6 : max o_a = 2, 6, 18, 54, 162, 486 (A <= 6), i.e. T_a = 3^a - 1, ratio 3 = 6/phi(6);
       P = 30: max o_a = 4, 12, 48, 180 (A <= 4), ratio -> 3.75 = 30/phi(30).
    For P = 6 the bound 8.2 is attained EXACTLY (#{x in [3, 3^a+1] coprime to 6} = 3^{a-1}-1 =
    T_{a-1}). So: everything that the time order inside a tower (angle b) and the
    successor/partial-sum self-reference inside a tower (angle c) can give is the ratio
    P/phi(P) >= 3 (2 and 3 are values, so 6 | P). Ratio < 2 along the 2-tower or 3-tower is
    NOT derivable from tower-internal constraints. Any proof of the tower target must use
    information from outside the tower: which integers are values (beyond "coprime to P is
    forbidden"), i.e. the predecessors of the tower's successor values.
    Amortisation (angle b): one occurrence of e restarts runs of all multiples simultaneously,
    but in the extremal tower schedule each lower occurrence pays for exactly one coprime integer
    of each higher counter, and the extremal words exist, so no global potential over a single
    tower can save the factor.
8.5 (Angle (a), predecessor counting; verdict.) Exact identity: for W >= 3,
       N(W) := sum_{3<=w<=W} m(w) = sum_{x value} |Succ(x) ∩ [3, W]|,
    and |Succ(x) ∩ [3,W]| <= min(m(x), W-2), nonzero only if s_1(x) = 3 + Q_first(x) <= W.
    With K(W) = #{x : s_1(x) <= W} this gives K(W) <= N(W) <= (W-2) K(W) — and K(W) <= N(W) since
    s_1(x) is itself a term <= W at a distinct time. The two inequalities are circular; neither
    the identity nor 8.2 bounds N(W) by W^{1+o(1)}. Moreover "N(W) < W for all large W" is
    equivalent to the contradiction itself (F(n+1) <= N(F(n)), and under CF F(n+1) > F(n) for
    infinitely many n), so it is a restatement, not a reduction. Verdict: predecessor counting
    alone gives nothing new; what it adds to 8.1 is only the trivial m(v) <= #values <= M(v).
8.6 (Where the extra input must come from.) By 8.1 the exact quantity controlling m(v) is the
    density of NON-values in (2, M(v)]. Under CF it is >= phi(P)/P >= 1/2 * 2/3 * ... and the
    tower ratio is 1/(non-value density). The tower target C < 2 for p = 2 needs non-value
    density > 1/2 at the relevant scale, i.e. that under CF at most half of the integers of size
    ~M are values. Since the values of size ~M are themselves the successors of earlier values,
    this is a statement about the predecessor side: V(X) := #values <= X must be <= X/2 (for the
    2-tower; <= X(1-1/C) in general). Under CF, V(X)/X <= 1 - phi(P)/P only. Target reformulated:
       (T*) under CF, liminf V(X)/X < 1/2 along the scales X = M(2^a).
    Note V(X) <= N(X) and every value <= X has a predecessor whose count passed it.

## 9. Third phase: global counting, fake worlds, weak unconditional targets

9.1 (Lattice model, several towers at once; verdict on item 1.) compute/t2/grid.py: letters are
    the elements of a divisor-closed set V; placing v requires 2 + sum_{d|v, d in V} o_d not
    coprime to P. Exhaustive search, P = 6:
       V = {2,3,6}:        max o = (2, 2, 10),
       V = {2,3,4,6,12}:   max o = (2, 2, 6, 10, 42), max total 62.
    Each counter saturates C8 SIMULTANEOUSLY (A(12) = 62 ~ 3 P(12) + 2 with P(12) = 20).
    Reason: the constraint is only checked on the counter of the letter being placed. A lower
    occurrence that pays for a coprime integer on the 2^a-counter also moves the 2^a*3-counter by
    one, but nothing is checked on that counter at that moment. Counters of non-values and of
    multiples are never "checked" except at their own occurrences. So joint consistency across
    multiples adds NO constraint beyond C8.
    Verdict: comparing counters of v | v' (including non-values, rad(P)^k, lcm of initial
    segments) cannot beat C8; the only checked event is "v occurs, its counter is a value".
9.2 (Meta-verdict: why NO recursion of the C5/C8 type can conclude.) Any bound of the form
       m(v) <= kappa (P(v) + C)   for all v          (kappa > 0)
    has worst-case solution h_kappa(v) = sum_t kappa^t f_t(v) (times constants), whose Dirichlet
    series kappa(zeta(s)-1)/(1 - kappa(zeta(s)-1)) has abscissa rho_kappa > 1 with
    zeta(rho_kappa) = 1 + 1/kappa, rho_kappa -> 1+ only as kappa -> 0. For kappa = 1 Hille's
    theorem (ordered factorizations H(n): H(n) < n^rho, and H(n) > n^{rho - eps} infinitely often,
    rho = 1.7286) gives infinitely many v with h(v) > v; presumably the same for every kappa.
    At such v the bound F(n+1) <= 2 + sum_{d|F(n)} h(d) does not force a decrease. So any proof
    must couple the multiplicity bounds with the DYNAMICS (which values are actually visited and
    in what order — the predecessor side), not with lattice combinatorics alone. This holds
    whatever density of non-values is established (it only lowers kappa).
9.3 (What the actual prefix forces under CF; item 2.) At N = 1e8: 107925 minimal values (all
    primes), the largest 3034331; the first missing integer is 640038; 120650 primes below
    max F have not yet appeared. Under CF P is divisible by all 107925 of them, so
    P/phi(P) >= 25.17 (C8 gives kappa >= 24.2) and j(P) is astronomically large (>= p_max).
    CF says: from now on no new prime ever appears; each of the 120650+ missing primes below 3e6,
    and every larger prime, is a non-value. Empirically new values arrive at rate
    dD/dN ~ 0.77 D/N ~ 0.011 per step at N = 1e8, and each is prime with probability
    1/ln v ~ 1/14 (1.5). If these two laws persisted, CF would be violated within ~1.3e3 steps;
    the observed mean gap between 3s at 1e8 is N/m(3) ~ 930. Value density: 1.000 on [1e5,2e5),
    0.404 on [1e6,2e6), 0.013 on [2e6,4e6): the frontier is sharp.
9.4 (Weakest sufficient empirical laws, precisely.)
    (L-dom) "3 is the most frequent value": m_N(v) <= m_N(3) for all v >= 4 and all N >= N0.
        Sufficient: under CF m(3) = K < inf so all multiplicities <= K, F bounded (00, L2),
        contradiction. Data: true for every N >= 125 up to 1e8 (dom.c).
    More generally: sup_v m_N(v) <= g(m_N(3)) for SOME function g — this is EQUIVALENT to the
        conjecture (if the conjecture holds, m_N(3) -> inf and g(K) := max{ m_N(v) : m_N(3) <= K }
        is finite). So L-dom is a quantitative, checkable strengthening of the conjecture.
    (L-sub2) sub-doubling along divisibility (I2): sufficient, data ratio <= 1.6.
    (L-new) "for infinitely many n, F(n+1) is a first occurrence with no earlier term > 1
        dividing it" is EQUIVALENT (U8), not weaker.
    (L-Omega) "infinitely many terms with Omega <= K" is EQUIVALENT (Cor B).
9.5 (Weak unconditional targets; item 3.) Let A be any set of integers with infinite complement.
    "Eventually all terms lie in A" implies CF (the integers outside A that are larger than the
    prefix never appear). And "eventually all FIRST occurrences lie in A" implies "eventually all
    terms lie in A": otherwise the finitely many values outside A would contain one occurring
    infinitely often, giving all integers by U8. For A = 2N ("eventually all terms
    even", equivalently "eventually all first occurrences are even" — equivalent by U8 because
    an odd value occurring infinitely often forces all integers): then late non-values contain
    all odd integers, so C8 holds with delta = 1/2, kappa = 1, i.e. m(v) <= P(v) + C and
    m(v) <= C H(v) (ordered factorizations), F(n+1) <= C' H(F(n)). By 9.2 (Hille) this is NOT
    contradictory by itself. Parity form of the dynamics: with y_w = c(w) mod 2, a value v may
    occur only if y_v = 1, and its occurrence toggles y on all multiples of v (a "lights out"
    game on the divisor poset). Halving: late, G = F/2 satisfies
        2 G(n+1) = c_T(2G(n)) + #{T < j <= n : G(j) | G(n)},
    i.e. the same rule for G with halved counts plus a frozen offset.
    Verdict: "infinitely many odd values" is the delta = 1/2 instance of exactly the same
    obstruction (9.2), so it is NOT easier with the present tools; I could not prove it. The
    same applies to "values coprime to 6 appear infinitely often" (delta = 1/3, kappa = 2).
    Unconditional fact on records (trivial but recorded): every record is a first occurrence;
    records are infinitely many (F unbounded, 03 1.7); I have no unconditional rate (data: 152
    records up to 1e6).

## 10. Fourth phase: m(4) versus m(3), order of visits, parity world

Notation: X_f(n) = least positive integer not among F(0..n-1) (first missing so far). An event at
time n >= 2 is the pair (k, Q) = (occ_n(F(n)), Q_n(F(n))); by U4, F(n+1) = 2 + k + Q.

10.1 (Frontier lemma, unconditional.) If F(n) = w is a first occurrence then w >= X_f(n), and every
    proper divisor e of w with 1 < e < X_f(n) has occurred, so
        F(n+1) = 3 + Q_n(w) >= 3 + #{ e | w : 1 < e < min(w, X_f(n)) }.
10.2 (Exact identity for 4 versus 3, unconditional.) For N >= 3:
        m_N(3) = #(1,0)-events,   m_N(4) = #(2,0)-events + #(1,1)-events      (times 2 <= n < N),
    and a (2,0)-event is the second occurrence of a value whose first occurrence was a
    (1,0)-event. Hence
        m_N(4) - m_N(3) = E11_N - U_N,
    E11_N = #(1,1)-events, U_N = #{ v : first occurrence of v was a (1,0)-event and v has NOT had a
    clean second occurrence by time N-1 } (either occ = 1, or the second occurrence had Q > 0;
    for primes Q is always 0, so U_N >= #primes occurring exactly once).
10.3 (Characterisation of (1,1)-events, unconditional.) Let w first occur at time n with Q_n(w) = 1.
    The unique earlier proper-divisor occurrence is a value d with occ_{n-1}(d) = 1, all other
    divisors e of w with 1 < e < w are unseen; in particular d's own proper divisors are unseen,
    so d's first occurrence was a (1,0)-event. Write w = d u (u > 1). Either u = d (w = d^2), or
    u is an unseen proper divisor and so is every prime q | w with q not dividing d; hence all
    prime factors of u outside d are >= X_f(n), and w >= 2 X_f(n). For d = 2 (occurs only once
    ever): w = 4, or w = 2u with u odd and every prime factor of u unseen (>= X_f(n)). For d an
    odd prime: d was unseen at its first occurrence t_d, so d >= X_f(t_d) and
    w >= X_f(t_d) X_f(n), which with w <= n+1 (U2) is impossible once X_f grows faster than
    sqrt(n) — the data has X_f ~ n^0.73 at 1e8.
10.4 (Data, compute/t2/ev4.c, N = 1e3..1e8.) At 1e8: #(1,0) = 107925, #(2,0) = 89032,
    #(1,1) = 1429, all with d = 2 (one is w = 4, all others w = 2u >= 2 X_f), U_N = 18893
    (= primes seen once), so m4 - m3 = 1429 - 18893 = -17464. Ratios stable over decades:
    E11/m3 = 1.1-1.5%, U/m3 = 17-18%.
    Cleanest sufficient statement for m_N(4) <= m_N(3) ("simplest arithmetic independence"):
       (S11)  #{ first occurrences of 2u, u odd > 1 with all prime factors unseen at that time }
              <= #{ primes occurring exactly once up to N }.
    Both sides are counts of first occurrences at the frontier: the right side are counts landing
    on unseen primes p >= X_f, the left side counts landing on 2u >= 2 X_f. The data margin is
    13x. Heuristic reason: values >= 2 X_f lie beyond the sharp frontier (value density 0.40 on
    [1e6,2e6) but 0.013 on [2e6,4e6) at N = 1e8, with X_f = 6.4e5), so few counts reach them.
    Proving S11 needs the frontier shape, i.e. again the order of visits.
10.5 (Order of visits; producer sets, unconditional but weak.) For every integer v (value or
    not) c_n(v) is nondecreasing in n, so w can be produced after time n only by
    v in Prod_n(w) := { v >= 2 : c_n(v) < w }, each at most once, and Prod_n(w) shrinks in n.
    Weakness: Prod_n(w) is infinite (every integer whose divisors > 1 are unseen has counter 2),
    so the bound m(w) - occ_n(w) <= #(Prod_n(w) ∩ future values) needs control of which unseen
    integers can still appear — the same missing input. Under CF one can restrict to integers
    sharing a prime with P, still infinitely many. Verdict: the tail-minimum chain plus the
    predecessor identity gives no rigorous gain beyond 3.5 and 10.1; I have no closing argument.
10.6 (Parity world does NOT collapse; definite.) In the all-even world, late occurrences of v
    alternate with an ODD positive number of proper-divisor occurrences, and this is all that the
    parity constraint says (the lights-out condition y_v = 1 before an occurrence is then
    automatic). Lattice model with base parity (grid2.py, P = 2, base 3, exhaustive):
       tower {2,4,8,16}: max m = 1, 2, 4, 8 (= 1 + sum of lower: kappa = 1 saturated);
       {2,3,4,6,12}: max m = 1, 1, 2, 3, 8 (m(12) = 1 + 1+1+2+3).
    So the alternation forces neither m_late(v) <= max over proper divisors nor finiteness; the
    recursion m <= 1 + P(v) is attained on chains and on the lattice simultaneously, and by 9.2
    (Hille) this is not contradictory. The generalisation from 2 to a prime q of P is C8 (the
    condition "c(v) not coprime to P" is a density statement mod rad(P)), with the same verdict.

## 11. Prime engine (B1) — verdict
Let T_k(N) = #{primes q : occ_N(q) >= k}, M = m_N(3) = T_1 (data: all primitive values are primes).
11.1 (Rigorous, unconditional.) For a prime q >= 5, its occurrences up to N include the successor of
    the (q-2)-th occurrence of every prime p with occ_{N-1}(p) >= q-2 and of the (q-3)-th occurrence
    of 4 (if occ_{N-1}(4) >= q-3), all at distinct times:
        occ_N(q) >= T_{q-2}(N-1) + [occ_{N-1}(4) >= q-3].
    Every prime second occurrence is a (2,0)-event (Q = 0 for primes), so occ_N(4) >= T_2(N-1) - 1.
    Hence T_k(N) >= #{primes q : T_{q-2}(N-1) + [occ(4) >= q-3] >= k}; e.g. every prime
    q <= min(M, T_2) + 2 occurs at least twice: T_2 >= pi(min(M, T_2 - 1) + 2) - 1.
11.2 (Verdict.) The engine only reaches primes q <= mu + 2, mu = max prime multiplicity
    (T_{q-2} = 0 beyond it; a prime's successors are <= its multiplicity + 2; mu = M in the data
    since 3 is the most frequent value, unproved in general), so it supplies at most pi(M+2) ~ M/log M primes to each level T_k, while the data has
    T_k ~ M k^{-0.38} (T_2 ~ 0.83 M). The closed engine has the degenerate minimal solution
    (T_1 = M, T_k = 1 for 2 <= k <= M: only the prime 3) up to the pi(M) small primes; the
    statement T_2 >= c T_1 is NOT provable from the engine: the second occurrences of the typical
    (large, near-frontier) primes come from composite predecessors. Again frontier input is needed.

## 12. Frontier (project's B2, B3) — first pass
12.1 (Measured.) S(N) := sum_{j<=N} 1/F(j) versus X_f(N): 311/396, 1503/2824, 7731/13064, 42873/99162,
    257278/640038 at N = 1e4..1e8, ratio 0.79, 0.53, 0.59, 0.43, 0.40. Since
    (1/X) sum_{x<=X} c_N(x) = S(N) + O(N/X), S(N) is the average counter; discoveries (counts >= X_f)
    therefore need counters ~2.5x above average, i.e. highly divisible terms (E9).
12.2 (Link with 03's early barrier, rigorous under CF.) For a non-value g, every term after T_g lies in
    R_g = {x : c_{T_g}(x) >= g}, a periodic set of density <= S(T_g)/g (Markov). So if
    S(T_g) <= (1-eps) g for one non-value g, values after T_g avoid a set of density >= eps, and
    Theorem 2.9 gives m(v) <= ((1-eps)/eps) P(v) + O(1) for late v — a C8-type bound with a new
    constant, which by the meta-verdict 9.2 / Prop 4.3 does not close the problem (for eps -> 1 the
    exponent rho_kappa -> 1+ but stays > 1). Closing via the barrier needs S(T_g) = o(g) along
    non-values g together with an argument beyond the recursion.
12.3 (B2 verdict.) I found no unconditional inequality forcing a positive proportion of discoveries
    into [X_f, 2X_f): the only unconditional relations linking counts and the frontier are
    X_f(N+1) >= m_N(3) + 3, X_f(N) <= D(N) + 1, first occurrences are >= X_f (2.10), and the
    divisor-pair identity sum F(n+1) = #{(j<=n) : F(j) | F(n)}, which bounds averages, not where
    individual counts land. (B3) The natural potential Phi = S(N) - X_f(N) is negative in the data
    but I have no monotonicity for it.

## 13. Quantitative barrier, crossing schedule, frontier potential — verdicts
Notation (CF): for a non-value g let sigma(g) = 1 + (last time t with F(t) < g); sigma is
nondecreasing in g, and every term at a time >= sigma(g) is > g.
13.1 (Crossing schedule; rigorous under CF, from 03's crossing lemma.) For every integer x and every
    non-value g with M(x) > g: the counter of x reaches g at a time s with F(s+1) < g, so
    s + 1 < sigma(g), i.e. c_{sigma(g)-2}(x) >= g. Equivalently: for every time t and x = F(t),
    w = F(t+1), and every non-value g < w, at most w - g occurrences of divisors of x (x included)
    happen in [sigma(g) - 1, t]. Taking the largest non-value g < w (g >= w - J by 3.4(ii)):
    after sigma(w - J) the term x has at most J divisor occurrences up to t.
    (So every counter must stay ahead of the schedule sigma: it passes each non-value g before the
    small terms < g die out.)
13.2 (Frozen decomposition; rigorous under CF.) Fix a non-value g, sigma = sigma(g),
    phi(x) = c_{sigma-1}(x) (periodic with period lcm F(0..sigma-1), phi <= sigma). For n >= sigma:
        F(n+1) = phi(F(n)) + lambda_n(F(n)),  lambda_n(x) = #{sigma <= j <= n : F(j) | x},
    with phi(F(n)) >= g (13.1/03 Cor 2.6) and every late divisor counted by lambda is > g.
    Hence F(n+1) <= sigma + sum_{d | F(n), d > g} m(d): the late sequence is the same kind of
    system with a frozen periodic offset. Verdict: this reproduces L2 (if late multiplicities were
    bounded, F would be bounded) and nothing more; the self-similarity means no contradiction can
    come from comparing early and late parts alone.
13.3 (Quantitative barrier; verdict.) The density of the periodic set R(g) = {x : phi(x) >= g} is
    <= S(sigma - 1)/g (Markov). Under CF an upper bound S(sigma(g)) <= (1 - eps) g makes late values
    avoid density eps, which by 12.2 + meta-verdict does not close. A bound S(sigma(g)) = o(g)
    would make late values a density-zero set, which still does not contradict anything proved
    (D(N) >= sqrt N is compatible with density 0). So the barrier route needs, besides a bound on S,
    a LOWER bound on the density of late values — none is available (the real sequence's values
    have density ~1 only below X_f, and under CF X_f is frozen at the first missing integer).
13.4 (Measured, unconditional candidate.) S(n) < X_f(n) for all 50 < n <= 1e7 (worst ratio 0.967 at
    n = 309; 0.79, 0.53, 0.59, 0.43, 0.40 at 1e4..1e8); S(N)/m_N(3) = 2.09, 2.18, 2.25, 2.30, 2.38 at
    1e4..1e8 (slowly increasing). Since X_f >= m(3) + 3 (2.4), "S(N) <= C m_N(3)" would imply
    S = O(X_f); but S <= C m(3) is itself a dominance-type statement (sum_v occ(v)/v versus occ(3)),
    no easier than L-dom.
13.5 (B2 verdict, final for now.) Landings: a landing at w >= Y at time n+1 needs c_n(F(n)) >= Y,
    i.e. a term with >= Y divisor occurrences. The only unconditional control on how many terms
    have large counters is sum_{n<N} F(n+1) = #{(j <= n < N) : F(j) | F(n)}, which has no
    nontrivial upper bound in terms of X_f. I found no unconditional inequality separating
    landings in [X_f, 2X_f) from landings above 2X_f.

STATUS: I have run out of productive rigorous ideas on the frontier with the present tools. Every
route (lattice recursions, towers, parity, prime engine, barrier) reduces to an upper bound on
how often counts land far above X_f, or equivalently a dominance statement, and none of the
available unconditional identities controls individual landings.
Best next experiment: for each time n record (i) the ratio F(n+1)/X_f(n) and whether F(n+1) is a
first occurrence, (ii) the "crossing events" of 03's lemma: for non-values g in (X_f(n), max] the
times when some term's counter passes g, and the size of the successor produced (< g by the
lemma). The empirical law to look for is a stationary distribution of F(n+1)/X_f(n) with an
exponentially small tail above 2 — it would pin down exactly which inequality (S11, L-dom, T*)
is closest to provable.

## 14. "The frontier dominates the average counter" (observation)
14.1 (Equivalent form; rigorous.) S(N) = sum_{j<=N} 1/F(j) >= H_{N+1} -> inf (F(j) <= j+1). Then:
       every integer occurs  <=>  there is a function phi with S(N) <= phi(X_f(N)) for all N.
    (=>) X_f(N) -> inf, so phi(x) := max{S(N) : X_f(N) <= x} is finite. (<=) S -> inf forces
    X_f -> inf. The same holds with m_N(3) in place of X_f(N) (m_N(3) -> inf iff the conjecture).
    So "S(N) <= C X_f(N)" (data: < X_f for all 50 < n <= 1e7) and "S(N) <= C m_N(3)" (data: ratio
    2.09..2.38 at 1e4..1e8, slowly increasing — may fail for fixed C) are SUFFICIENT FORMS, in the
    same family as L-dom; the "some phi" versions are equivalent to the conjecture. They are the
    first sufficient forms involving only global quantities (no individual multiplicities, no
    primes). Unconditional comparisons available: S(N) >= log X_f(N) (every w < X_f occurred),
    S(N) >= sum_k T_k(N-1)/(k+2) >= m_{N-1}(3)/3 (prime engine 11.1), X_f(N+1) >= m_N(3) + 3.
    All are lower bounds on S; the needed direction (upper bound on S) is the hard one.
14.2 (The averaging route; definite gap.) Proposed route: S large => (via
    sum_{3<=v<V} occ(v)/v <= max_{v<V} occ(v) log V and sum_{v>=V} occ(v)/v <= N/V) some value
    v < V has occ(v) >= psi(S) -> inf => if v is prime or 4, X_f >= occ(v) + 3 (pure counter);
    if v is composite, use freeze stretches. The gap, located precisely:
    (a) Choice of V. With only S >= log N, taking V with N/V << S forces V >= N/log N, and the
        averaging gives max_{v<V} occ(v) >= (S - N/V)/log V, which for S ~ log N is O(1): nothing.
        If S >= N^beta (e.g. if typical terms are <= n^{1-beta}; 03 Prop 3.3 gives only a liminf
        statement), V = N^{1 - beta/2} gives a value v < N^{1-beta/2} with occ(v) >= N^beta/(2 log N)
        — but v is not small; this is just Prop 2.8 (unbounded multiplicities) with a location.
    (b) Small values. For FIXED V the conclusion "some v < V has occ(v) -> inf" is exactly
        H2 (some value recurs infinitely often), i.e. the conjecture. Under CF every fixed window
        [3, V) carries bounded mass sum_{v<V} m(v)/v < inf while S(N) -> inf is carried by values
        tending to infinity. Nothing in the averaging inequalities excludes this: any abstract
        sequence with F(n) -> inf at a polynomial rate n^{a}, a < 1, has S(N) ~ N^{1-a}/(1-a) -> inf,
        bounded mass on every fixed window, and satisfies both averaging inequalities.
    (c) Composite v. A composite value with K occurrences has K distinct successors >= k+2, but its
        frozen stretches are consecutive integers around s ~ c(v), not an initial segment; they
        raise X_f only if they start below X_f. Under CF the poverty lemma (03 2.1) says the
        first-occurrence successors s_1(v) = 3 + Q_first(v) tend to infinity along values, so
        frozen stretches of all but finitely many values start above any fixed level. Only pure
        counters (minimal values, 4) start at 3/4, and under CF there are finitely many of them,
        each with multiplicity <= J.
    Verdict: the averaging route cannot give X_f(N) >= psi(N); the step "S large => a SMALL value
    with many occurrences" is equivalent to H2, i.e. to the conjecture. No intermediate
    unconditional link between S and X_f is available beyond the lower bounds in 14.1.

## 15. Focused attempt on S11 — verdict
Data used (02 §8): discovery landing ratio rho = F(n+1)/X_f(n) stationary (median 2.15, P(rho>=2) =
0.61, hard edge ~5.3 = max/X_f); among discoveries with rho >= 2 exactly 1/4 are = 2 mod 4;
U/E11 = 8.4..13.2.
15.1 (Rigorous reduction to 2p, under an explicit hypothesis.) Let Max(n) = max_{j<=n} F(j).
    If Max(n) < 2 X_f(n)^2, then every (1,1)-event at time n with d = 2 is w = 2p with p a prime,
    p >= X_f(n), p unseen at time n (and w >= 2X_f(n), i.e. rho >= 2).
    Proof: by 10.3, w = 2u with u odd > 1 and every prime factor of u unseen, hence >= X_f(n). If
    u had two prime factors, w >= 2 X_f(n)^2 > Max(n) >= F(n) = w. Odd-prime d events are excluded in
    the same way (w >= X_f(t_d) X_f(n)) once X_f(t_d) X_f(n) > Max(n). ∎
    The hypothesis cannot be proved unconditionally with present tools: Max(n) <= n+1 and
    X_f >= m(3)+3 would need m(3) >~ sqrt(n), far stronger than the conjecture (data: X_f ~ n^0.7,
    so Max/X_f^2 -> 0 numerically, Max/X_f ~ 5.3).
    Under it, S11 reads: E2p_N := #{first occurrences of 2p, p prime unseen} <= U_N.
15.2 (Structural handles examined; none works.)
    (a) Injection E2p -> primes: 2p first-occurs (followed by 4: count 1+1+2+2p-occurrence), and p,
        if it ever appears, appears later as a (1,0)-event. This injects E2p into the set of
        primes discovered after their double, giving only E2p <= m(3) + (pending p), i.e.
        m4 - m3 <= m3 - U + pending: no sign information. An injection into U (primes seen EXACTLY
        once at time N) fails because such p can recur (frontier primes recur via composite
        landings), and nothing links the recurrence of p to the event at 2p.
    (b) Window amortisation (at most c events 2p-unseen between consecutive new primes): the
        events are landings of independent-looking discoveries; the gaps between 3s are
        exponential (E6), and nothing in the dynamics couples a landing on 2p to a landing on a
        prime. No structural bound.
    (c) The 4 after 2p: its successor is occ(4)+3, a small value; this links E2p to the atom family
        of 4 but not to U.
    Verdict: no structural comparison exists with the present tools; S11 is a comparison between
    two LANDING statistics.
15.3 (Exact sufficient landing statement.) Write S11 as (i) + (ii) with a constant alpha in (0,1):
    (i) E2p_N <= alpha * m_N(3) + C,   (ii) U_N >= alpha * m_N(3) - C.
    Data: E2p/m3 ~ 0.013, U/m3 ~ 0.175, so alpha = 0.1 has margins 7x and 1.75x.
    (i) is a statement about the arithmetic of discovery landings: among discoveries landing at w,
    the event "w/2 is an unseen prime" must be rarer (by the factor alpha relative to the prime
    discoveries) than "w is an (unseen) prime". In the data this holds because w/2 ~ (rho/2) X_f
    with rho mostly ~2, where the seen density is ~1 (frontier region [X_f, 1.2X_f] is 99% seen),
    while w ~ 2X_f sits where about half is unseen. So (i) needs: the stationary landing law
    (rho-distribution) + the seen profile s(y/X_f) + independence of "w prime / w/2 prime" from
    the landing. (ii) is a RECURRENCE statement for frontier primes (a positive proportion of
    discovered primes has not recurred yet), also a landing statement (revisits of primes).
15.4 (Plausibility of a sieve / second-moment proof; verdict.) Both (i) and (ii) need the landing
    values c_n(F(n)) = sum_{d|F(n)} occ_n(d) to be equidistributed in residue classes mod small
    primes (to sieve for primality of w and of w/2), i.e. a level-of-distribution statement for a
    deterministic, self-referential sequence. The weakest instance, distribution mod 2 of
    discovery landings, already implies "infinitely many odd values", which §9.5/§10.6 showed is
    out of reach (it is the delta = 1/2 case of the same obstruction). There is no mixing mechanism
    in the dynamics that a second-moment argument could exploit (the counts are exact functions of
    the past, not sums of weakly dependent variables). Verdict: S11 is not provable by a
    sieve/second-moment argument with known techniques; it is a genuine equidistribution statement
    about landings, and the data (exact 1/4 share of 2 mod 4, primality at rate 1/log) indicate it
    is TRUE as an empirical law but give no handle.

## 16. Fifth phase: renewal/scaling, predecessor graph, order of visits

16.1 (Predecessor graph; verdict: DEAD as a source of contradictions.) The trail n -> (F(n),F(n+1))
    uses each edge once; in-degree = out-degree = m(v) up to the two endpoints. For any weight w,
    summing w over in-edges minus out-edges gives the telescoping identity
    sum_{n<N} (w(F(n+1)) - w(F(n))) = w(F(N)) - w(1), and nothing else: every flow/conservation law
    on this graph is this identity. All non-trivial content is in the successor constraints
    (s_i(v) distinct, increasing, >= i+2, >= s_1(v)+i-1, <= M(v); predecessors of w distinct with
    counters passing w), which are already exploited in §§2-15. With w = log, 1/v, Omega,
    1[coprime to q] one only gets inequalities of type 16.2.
16.2 (By-product, unconditional.) Writing m'(v) = occ_{N-1}(v):
       sum_{n=1}^{N} log F(n) = sum_v sum_{i<=m'(v)} log s_i(v) >= sum_v log((m'(v)+2)!/2),
       S(N) - 1 = sum_v sum_{i<=m'(v)} 1/s_i(v) <= sum_v sum_{i<=m'(v)} 1/max(i+2, s_1(v)+i-1).
    Data: sum log (m+1)! / sum log F = 0.53, 0.51, 0.49 at 1e5..1e7 — valid but slack by ~2x;
    under CF both sides grow and nothing is contradicted.
16.3 (Order of visits / comparison principle; verdict: no pathwise comparison.) Seeds that are
    one-term perturbations of the true prefix (seedsim.c; replace F(14)=6 by 5 or 12, or append a
    term) give primitive-first counts at 1e3, 1e4, 1e5, 1e6 of e.g. (30,154,678,3444) and
    (34,141,697,3456) versus (32,145,684,3437) for the unperturbed prefix of the same length: the
    sign of the difference changes along time. So there is no monotone coupling "seed A dominates
    seed B => m^A_N(3) >= m^B_N(3) - C"; the differences behave like a random walk of size ~
    sqrt(m3). The rule mixes: after one perturbed step the next value is a count of a DIFFERENT
    integer, so no order-preserving structure exists on trajectories. Seed data can only become
    theorems through statistical statements, not through comparison.
    Simplest statement that genuinely uses the order (recorded): the crossing schedule 13.1 and
    the frozen decomposition 13.2 — both rigorous, neither closing.
16.4 (Renewal / scaling: exact atom decomposition; rigorous.) For j >= 3, every occurrence of j at
    time n+1 comes from an event (k,Q) with k + Q = j-2 at a predecessor v. Split predecessors into
    ATOMS (primes, 4, 2q with q prime) and BULK (everything else). Exactly:
       m_N(4) = #(2,0) + #(1,1) = T2prim_N + E11_N,
    and when all primitive values are primes (true at every N <= 1e9, 02 §3) T2prim_N = T_2(N),
    the number of primes seen at least twice. Hence
       m_N(4)/m_N(3) = 1 - U_N/m_N(3) + E11_N/m_N(3).
    Data at 1e9: 1 - 0.174 + 0.0132 = 0.839 vs measured 0.840 (difference = boundary terms). Similarly
    m_N(5) = #(3,0) + #(2,1) + #(1,2) with #(3,0) = T_3 (primes seen >= 3 times, incl. 3 itself);
    data G(3) = T_3/T_1 = 0.742 vs c(5) = 0.765, the remaining 0.023 being 2q-second-occurrences
    with q unseen, 4's second occurrence (1) and first occurrences with Q = 2.
    So the stationary constants c(j) = lim m(j)/m(3) are, up to small explicit corrections,
       c(j) = G(j-2) + eps(j),   G(k) = fraction of primes seen >= k times,
    i.e. the profile at small values is the TAIL of the prime-multiplicity distribution. Deriving
    0.84 is equivalent to deriving U/m3 = 1 - G(2) = 0.174 (stationary 0.172..0.183 over 1e5..1e9).
16.5 (Conjectural limit object and the equation for G; heuristic.) Primes are discovered at the
    frontier (rho_0 ~ 2.15 X_f) uniformly in M-time; a prime y then receives revisits only from
    BULK landings (atom predecessors reach only values <= max multiplicity + 3 << X_f). If revisit
    landings at a seen integer y at time t have intensity lambda(y,t) = h_rev(y/X_f(t)) /
    (X_f(t) s(y/X_f(t))) per step (h_rev = stationary revisit-rho density, s = seen-fraction
    profile, both measured stationary in 02 §8), then with a = dlog X_f/dlog N and
    x = y/X_f(t) decreasing from rho_0:
       Lambda(x) = (N/X_f)/a * integral_x^{rho_0} h_rev(xi) / (xi s(xi)) dxi,
    occurrences beyond the first are ~ Poisson(Lambda), and
       G(k) = E_x[ P(Poisson(Lambda(x)) >= k-1) ],  x distributed as the scaled position of a
       uniformly chosen seen prime (density proportional to the discovery law pushed by X_f growth).
    Stationarity of G requires (N/X_f) * h_rev(xi) to be stationary for xi ~ 1..2: N/X_f grows
    (77, 101, 156, 212 at 1e6..1e9), while the revisit mass above X_f falls (P(rho>=1) 12% -> 6%,
    ~0.8x per decade) — the product is not obviously constant, so either the measured h_rev must be
    taken per seen integer near xi (s(xi) also drifts) or the Poisson model is too crude. This is
    the self-consistent equation to test; handing it to notes/06 (notes/06) — needed
    data: per-integer revisit counts of primes as a function of age measured in X_f-growth, which
    directly tests "Poisson(Lambda)" and gives G(2).

## 17. Test of the revisit model 16.5 (compute/t2/primeage.c; measured)
For every prime value p at N = 1e6, 1e7, 1e8: x = p/X_f(N), r = occ_N(p) - 1 (revisits).
17.1 At 1e8 (107,925 primes), by x-bin: mean r / var-to-mean / P(r=0) / exp(-mean r):
       [1.0,1.3): 6.92 / 1.64 / 0.007 / 0.001     [1.3,1.6): 2.78 / 1.44 / 0.112 / 0.062
       [1.6,2.0): 1.01 / 1.29 / 0.419 / 0.366     [2.0,2.5): 0.32 / 1.13 / 0.739 / 0.724
       [2.5,3.0): 0.10 / 1.09 / 0.909 / 0.905     [3,4):     0.025 / 0.98 / 0.975 / 0.975
    Below x = 1 every prime has been revisited (P(r=0) = 0; mean r 19 at x ~ 0.85, 1272 at x < 0.05,
    strongly over-dispersed there). NEAR THE FRONTIER the revisit count is close to POISSON (var/mean
    1.0-1.3, P(r=0) ~ exp(-mean)), with mean Lambda(x) decaying roughly like exp(-2.5 x) on [1,3.5].
17.2 U/m3 = 0.172, 0.178, 0.175 at 1e6, 1e7, 1e8 is stable, but Lambda(x) and the scaled prime
    density pi(x) (seen primes per unit x, / m3) are NOT individually stationary in the X_f scaling:
       mean r on [1.6,2): 1.56, 0.80, 1.01;  pi on [1.6,2): 0.325, 0.304, 0.324;  pi on [2.5,3): 0.10,
       0.05, 0.065 — they compensate. X_f is a noisy scale (it jumps when long-missing integers are
       filled); a smoother scale (M = m(3), or the seen-half-point) should be used for a limit object.
17.3 Resulting exact-plus-measured formula for the constant 0.84:
       c(4) = 1 - integral pi(x) P(r=0 | x) dx + E11/m3,
    where essentially only primes above ~1.5 X_f contribute to the integral. So 0.84 is a functional
    of the frontier: of where primes are discovered (rho-law), how fast the frontier sweeps past them,
    and the near-Poisson revisit intensity. A first-principles derivation needs a model for the
    revisit intensity Lambda(x) — this is notes/06's object; my line (renewal/scaling)
    ends here with this reduction: the small-value profile c(j) = G(j-2) + eps(j) is determined by
    the frontier revisit law.

## 18. Sweeping-counter mean-field theory (project's new angle)

18.1 (Exact part, rigorous; collected.) For a value v: s_{i+1}(v) - s_i(v) = 1 + #{proper-divisor (>1)
    occurrences strictly between} (U5); the counter of every integer x visits each integer of
    (2, M(x)] exactly once (U11); hence Succ_N(v) is a set of occ_{N-1}(v) distinct values inside
    [s_1(v), c_{N-1}(v)], i.e. the seen fraction of that interval is >= theta_v := occ/(c - s_1 + 1).
    For a prime p (and 4) theta = 1 and the interval is [3, occ+2] ([4, occ+3]).
    Lower bounds on the seen fraction of an interval from SEVERAL counters need disjointness of
    successor sets, which fails in general (two counters can be sampled on the same integer at
    different times; the pairs differ). Verdict on "D(N) >= N^{1/2+eps} from counters": NOT obtained.
    The pair/graph constraints alone (distinct successors, s_i >= i+2, in-degree = out-degree) are
    satisfied by a near-complete value->successor graph on ~sqrt(N) values, so any improvement must
    use the counting rule F(n+1) = sum_{d|F(n)} occ_n(d) quantitatively (e.g. that a value with
    ~D occurrences and two proper divisors with ~D occurrences has successors ~3D, exceeding the
    value range); I could not turn this into a proof.
18.2 (Measured: the seen-profile is an INDEPENDENT union of successor sets.) compute/t2/sweep.py:
    predicted seen(y) = 1 - prod_{v : s_1(v) <= y <= c_N(v)} (1 - theta_v) versus actual, binned
    in y/M (M = m(3)):
       1e7:  y/M = 7, 8, 9, 10, 12, 14, 16: actual .959 .859 .709 .534 .266 .110 .038
                                               predicted .957 .857 .702 .533 .255 .102 .034
       1e8:  y/M = 8, 9, 10, 12, 14, 16, 18: actual .977 .910 .791 .497 .264 .127 .055
                                               predicted .976 .909 .788 .494 .258 .121 .051
    Agreement to 0.01 everywhere. Decomposition of the hazard -log(1 - seen): at y/M >= 8 more than
    90% comes from values v >= 10^4 (bulk values, each occurring a few times); values < 1000 give
    < 4%. CORRECTION to the sweeping picture: small values do NOT sweep the frontier; their counters
    sit at kappa(v) M with kappa(v) = sum_{d|v, d>=3} c(d) <= ~5 (e.g. kappa(12) = 3.13, kappa(24) =
    4.24) and cover [0, ~5M]; primes cover [3, M] completely (theta = 1); the frontier X_f/M ~ 6-8
    and everything above is produced by BULK landings.
18.3 (Measured: the landing law is K of a random integer.) For a term y, F(n+1)/M = K_n(y) :=
    sum_{d|y} occ_n(d)/M exactly. Replacing each bulk term y (>= 2048) in the last 2% of 1e8 by a
    random integer of the same size and computing K: quantiles of landing/M (actual vs random)
    q=.25: .587/.593, .5: 1.544/1.557, .75: 3.142/3.157, .9: 5.694/5.735, .99: 12.66/12.76,
    .999: 19.36/19.38; P(>= X_f/M) .0905/.0922. So the landing law is determined by the profile
    c(d) = occ(d)/M of the (small) divisors and the arithmetic randomness of terms.
18.4 (Measured: revisit intensity from the landing law.) With lambda = landing density per step
    in units of M, a seen integer at height x receives on average
       Lambda(x) = (n/M)/a * E[ integral_x^{x0} lambda(xi)/xi dxi ],  x0 = discovery height,
    revisits (a = dlog M/dlog N ~ 0.79). Prediction at 1e8 (n/M = 927) vs measured mean revisits of
    primes (§17): x/X_f = 1.15: 4.6 vs 6.9; 1.45: 2.07 vs 2.78; 1.8: 0.81 vs 1.01; 2.25: 0.28 vs 0.32;
    2.75: 0.087 vs 0.100; 3.5: 0.013 vs 0.025. Right shape, ~25% low (discovery heights approximated by
    all landings >= X_f; n/M taken constant).
18.5 (The mean-field system — closes on ONE unknown function.) Unknown: the small-value profile
    c(d) = lim occ_N(d)/M (d = 3, 4, ...; c(3) = 1).
    (MF1) Landing law: lambda = Law( sum_{d | Y, d >= 3} c(d) ), Y a "random integer"
          (independent divisibility events 1[d | Y] with the true joint law), plus the atom part:
          a prime term's successor is small (k+2), a 2q term's successor is 3 + occ(q) + k.
    (MF2) Seen profile: s(x) = 1 - exp(-H(x)), H(x) = hazard accumulated from the successor sets
          (18.2), in the bulk H(x) = (n/M)/a * integral_x^inf lambda(xi) (1/xi) dxi-type expression
          (each landing at height xi marks one integer; heights drift down by the factor M growth).
    (MF3) Revisits of seen primes: Poisson(Lambda(x)) with Lambda from 18.4; G(k) = E_x[P(1 +
          Poisson(Lambda(x)) >= k)] over seen primes (positions x from the discovery law and drift).
    (MF4) Small values: c(j) = G(j-2) + eps(j) (16.4), eps from the 4- and 2q-families.
    (MF5) Growth: dM/dN = P(landing on an unseen prime) = integral lambda(xi)(1 - s(xi)) / ln(xi M) dxi,
          which fixes n/M and closes the time scale.
    Iteration: c -> lambda (MF1) -> s, Lambda (MF2, MF3) -> G -> c (MF4), with n/M from MF5.
    Links MF1, MF2, MF3 verified separately on data (18.2-18.4, 17.1); the full fixed point is NOT
    yet solved — handed to notes/06 (notes/06), with sweep.py, kmodel.py, primeage.c.
    Note the time scale: MF5 gives dM/dN ~ (density of landings above X_f) / log M; with the
    stationary landing law this is ~ c0 / log M, i.e. M ~ N / log N — the measured N/(log N)^4
    therefore needs a slow drift of the scaled quantities (X_f/M grows 4 -> 7), which the fixed point
    must reproduce; this is the sharpest quantitative test of the theory.
18.6 (Rigorous kernel in this language.) "Terms are arithmetically random" in the weakest form
    needed: for every finite set Q of primes, some term > 1 is coprime to all of Q. This is
    EQUIVALENT to the conjecture (=> trivially; <= by 3.1: under CF all terms share a prime with
    the finite P). So the mean-field input (MF1) is exactly as strong as the conjecture in its
    qualitative form.
18.7 (The 2q interleaving; verdict: DEAD.) For q prime, the counter of 2q is 3 + occ(q) + occ(2q)
    (m(2) = 1), so the k-th occurrence of 2q is followed by 3 + a_k + k, a_k = #occurrences of q
    before it. Merge the occurrences of q and 2q into one time-ordered word over {q, 2q}; the k-th
    2q-letter sits at position a_k + k, hence Succ(2q) = {3 + pos : the letter at pos is 2q}: the
    integers marked by 2q are 3 + (positions of 2q-letters), the skipped ones 3 + (positions of
    q-letters). q itself marks [3, occ(q)+2] (atom). Avoiding all primes in its range only
    requires the q-letters to sit at the prime positions; q's occurrences are caused by OTHER counters
    landing on q, so nothing in the pair (q, 2q) constrains the word. No forcing exists inside the
    simplest non-atomic family.

## 19. Randomized-bulk model: it reproduces everything, and in it the conjecture is a theorem

19.1 (Model R(T0, eps).) F(0) = 1. If F(n) < T0 apply the true rule. If F(n) >= T0, draw Y_n uniformly
    among the integers of [F(n)(1-eps), F(n)(1+eps)] (independently of the past) and set
        F(n+1) = 2 + occ_n(F(n)) + sum_{d | Y_n, 1 < d < Y_n} occ_n(d),
    i.e. the term keeps its own occurrences but its proper divisors are those of a random integer of
    the same size. With T0 = inf this is the true sequence. (compute/t2/surrogate.c)
19.2 (Measured: R reproduces the statistics.) At N = 1e6 / 1e7 (true sequence = T0 = inf first):
       true:            m3 = 3441 / 18679, m4/m3 = .846/.836, m5/m3 = .776/.763, m6/m3 = .735/.714,
                        X_f/M = 3.80/5.31, max/M = 18.4/23.7
       R(1e4, 0.1):     m3 = 3497 / 18694, m4/m3 = .834/.836, m5/m3 = .776/.774, m6/m3 = .711/.714,
                        X_f/M = 4.34/5.27, max/M = 18.1/23.3
       R(100, 0.1):     m3 = 3515 / 18546, m4/m3 = .835/.853, m5/m3 = .770/.769, m6/m3 = .704/.714,
                        X_f/M = 4.56/5.45, max/M = 17.1/23.1
    So the arithmetic correlations between a bulk term and its own divisors are statistically
    irrelevant: only the counting mechanics + exact small (atomic) values matter. (In R a new prime
    term is not followed by 3; instead 3 follows a first occurrence whose random Y is prime — same
    rate, as the data show.)
19.3 THEOREM (R). For every 0 < eps <= 1/2 and every T0 >= T* (an absolute constant making the
    prime number theorem bound below valid), almost surely every positive integer occurs in R(T0,eps).
    Proof.
    (i) Deterministic facts kept by R: 1 occurs exactly twice and all later terms are >= 3 (the
        count always includes the two 1s and the current index); the counted indices are distinct
        elements of {0..n} plus possibly a double count when F(n) | Y_n, so F(n+1) <= 2n + 4.
        For a term v < T0 the true rule applies; the k-th occurrence of 3 (3 < T0) is followed by k+2.
    (ii) Let B_N = #{n < N : F(n) >= T0}, H_N = #{n < N : F(n) >= T0, Y_n prime}. On {Y_n prime},
        F(n+1) = 2 + occ_n(F(n)); for a fixed bulk value v these successors are distinct (occ_n(v)
        strictly increases along v's occurrences), so each bulk value v contributes at most D_N
        events to H_N, where D_N = #distinct values among F(0..N). Hence H_N <= Dbulk_N * D_N with
        Dbulk_N = #distinct values >= T0, and D_N <= T0 + Dbulk_N.
        By PNT in [x(1-eps), x(1+eps)], P(Y_n prime | past) >= 1/(2 log x) >= 1/(3 log n) for
        x = F(n) in [T0, 2n+4] and n large. Write p_n for this conditional probability. H_N - sum p_n
        is a martingale with bounded increments, so H_N / sum_{n<N} p_n -> 1 a.s. on {sum p_n = inf}.
        Case B_N >= N/2: sum p_n >= N/(6 log N), so a.s. for all large such N, H_N >= N/(7 log N),
        giving Dbulk_N >= sqrt(N/(8 log N)) - T0.
        Case B_N < N/2: some v < T0 occurs >= N/(2T0) times; its successors (true rule) are strictly
        increasing distinct values, so D_N >= N/(2T0) and Dbulk_N >= N/(2T0) - T0.
        So a.s. Dbulk_N >= N^{1/2}/(3 sqrt(log N)) for all large N.
    (iii) Let G_n = {F(n) >= T0 and F(n) occurs for the first time at n} (determined by the past) and
        E_n = G_n ∩ {Y_n prime}. On E_n, F(n+1) = 2 + 1 + 0 = 3. P(E_n | past) = 1_{G_n} p_n >=
        1_{G_n}/(3 log n), and sum_{n<N} 1_{G_n}/(3 log n) >= Dbulk_N/(3 log N) -> inf a.s. by (ii).
        By Levy's extension of the Borel-Cantelli lemma, E_n occurs infinitely often a.s.; hence 3
        occurs infinitely often, and by (i) its successors are 3, 4, 5, ... ; 1 and 2 occur at the
        start. ∎
19.4 (What this isolates.) The proof uses exactly one random input: at first-occurrence times of bulk
    values, the "divisor carrier" Y_n is prime with probability >~ 1/log n, conditionally on the past.
    In the true sequence Y_n = F(n), and the event becomes "the new value F(n) is prime" — the
    conjecture itself (U8). Everything else (the sqrt N growth of new values (U7 analogue), the
    martingale counting, the odometer of 3) has a deterministic counterpart already proved. So the
    obstruction is precisely: show that the deterministic new values are not all composite — a
    statement about primes in the specific sequence of new values, with no dynamical leverage, since
    the model shows the dynamics is indifferent to the arithmetic of bulk terms.
19.5 (Deterministic carriers; measured.) Replacing the random carrier by Y_n = F(n) + h (h = 1, 2, 6;
    compute/t2/detsur.c, T0 = 100) gives at 1e7: m3 = 18708, 18706, 18510; m4/m3 = .837, .832, .841;
    m5/m3 = .763, .758, .771; X_f/M = 5.53, 5.24, 4.70 — the same statistics as the true sequence
    (h = 0). So the true rule sits in a large "universality class" of deterministic rules; for the
    rule with shift h the conjecture is equivalent to "infinitely many first occurrences y with y + h
    prime". The difficulty is exactly the primality of the (deterministic) new values; the dynamics
    neither helps nor hurts. Conversely a carrier that forces primes (e.g. Y_n = next prime >= F(n)
    at first occurrences) makes the conjecture trivial for that rule.
    How much randomness Theorem R needs: only P(Y_n prime | past) >~ 1/log n at first-occurrence
    times; randomising residues modulo small primes alone does not give this (primality needs the
    full size scale), so no "partially random" carrier short of the PNT-scale randomness suffices
    for that proof.

## 20. Weaker randomness; where the difficulty sits; first look at proj_{2,3}

20.1 (Mixed models; measured.) compute/t2/mixed.c, T0 = 100, eps = 0.1, at 1e7:
       MODE 1 (random carrier ONLY at first occurrences of bulk values, true rule elsewhere):
              m3 = 18723, m4/m3 = .837, m5/m3 = .757, m6/m3 = .712, X_f/M = 4.94
       MODE 2 (random carrier only at RE-occurrences, true rule at first occurrences):
              m3 = 18651, m4/m3 = .833, m5/m3 = .757, m6/m3 = .715, X_f/M = 5.69
    Both are statistically faithful.
20.2 THEOREM R' (MODE 1). In the model with the true rule everywhere except that at the first
    occurrence of a bulk value (>= T0) the proper divisors are those of a random Y_n as in 19.1,
    every positive integer occurs almost surely.
    Proof. Successors of a value v at its non-first occurrences follow the true rule, so they are
    strictly increasing: the successors of v at its occurrences 2, 3, ... are distinct values, so
    occ_{N-1}(v) - 1 <= D_N and N <= D_N (D_N + 1); hence Dbulk_N >= sqrt(N) - T0 - 1. Step (iii) of
    19.3 applies verbatim (it only uses randomness at first-occurrence times). ∎
    In MODE 2 the event "3 after a bulk first occurrence" is "the new value is prime", deterministic:
    no proof. So the ENTIRE difficulty sits at first-occurrence steps; the randomness at re-occurrences
    is irrelevant both statistically (20.1) and for the proof.
20.3 (Minimal random input.) The proof of 19.3/20.2 needs only: at first-occurrence times n of bulk
    values, the event "successor = 3" has conditional probability >= c/log n given the past (Levy's
    Borel-Cantelli), plus F(n+1) <= poly(n) to keep log n scales. Equivalently ONE random bit per
    first-occurrence step with success probability c/log n suffices ("with probability c/log n the new
    value behaves like a prime"). Without conditional control, pairwise independence of these events
    with sum P = inf also suffices (Erdos-Renyi / Kochen-Stone). Randomising residues modulo a fixed
    set of small primes does NOT suffice (it does not produce primality); randomness at re-occurrences
    is useless.
20.4 (Deterministic surrogates; verdict.) Y_n = F(n) + h (19.5) is faithful; its conjecture is "infinitely
    many first occurrences y with y + h prime" — consecutive-integer coprimality changes nothing visible
    (no easier). A deterministic carrier that is faithful AND provable exists trivially (e.g. at the
    j-th bulk first occurrence use Y = next prime >= F(n) iff j is a multiple of ceil(log F(n)), and
    Y = F(n) otherwise): faithful by design, 3 recurs because first occurrences are >= sqrt(N) in
    number — but it builds the answer in and says nothing about F. A meaningful provable deterministic
    surrogate would need a carrier whose primality along the (uncontrolled) sequence of new values can
    be proved — the same difficulty.
20.5 (proj_{2,3}: the CF world is a CLOSED deterministic system.) In proj_S (relation g_S(x) | g_S(y),
    g_S = S-smooth part), the counter of a term depends only on its class s = g_S(term):
    c_n(s) = A_n + sum_{t | s, t > 1 S-smooth} o_n(t), A_n = #class-1 terms. If class 1 never recurs
    after T, A is frozen and the class sequence obeys s_{n+1} = g_S(c_n(s_n)) — no freedom left. So the
    "upgraded word model with the periodic arithmetic input" is exactly this system, and "no infinite
    consistent schedule" means: from EVERY state (A, o, s) the orbit reaches class 1.
    Measured (compute/t2/class23.py, class23_adv.py): 300 random states all reach class 1 within 10
    steps (mean 2.7); hill-climbing over states finds survival at most 24 steps. The true proj_{2,3}
    sequence (proj23.py) has class-1 frequency 0.340 (≈ phi(6)/6 + ...), max gap 11, 16, 18, 20 at
    1e3..1e6 (log-like growth).
20.6 (proj_{2,3}: rigorous reductions.) Suppose an orbit never reaches class 1.
    (a) Every class is visited finitely often: if s were visited infinitely often, take such s minimal
        in divisibility; eventually no proper divisor class is visited between visits of s, so its
        counts increase by exactly 1 per visit, and among 4 consecutive integers one is coprime to 6.
    (b) Hence the visited classes 2^a 3^b have a + b -> inf, i.e. the counts c_n have
        v_2(c_n) + v_3(c_n) -> inf.
    (c) Counting in a window (n/2, n]: the n/2 visits produce counts that are distinct per class,
        are <= n + A, and have class height >= K(n) (the least a+b of a successor class in the window);
        integers <= X whose 3-smooth part has height >= K number <= 2X 2^{-K/2}; there are
        <= (log_2(n+A)+1)(log_3(n+A)+1) classes. So n/2 <= 4 (log n)^2 (n+A) 2^{-K(n)/2}, i.e.
        K(n) <= 4 log_2 log n + O(1). Together with (b): K(n) -> inf but K(n) = O(log log n).
    No contradiction yet; the system is concrete enough for a dedicated attack (next).

## 21. Review of notes/05_variants.md §3 (Theorems 3.2, 3.3 for proj_S) — VERDICT: CORRECT

Checked line by line (commit 7cb196f of 05).
- Lemma 3.1: if g(a(n)) = 1 then a(n+1) = K_n(1) = #{j <= n : a(j) coprime to P}: the k-th coprime
  term is followed by k. Correct (includes the seed in the count; harmless).
- Thm 3.3 (i): a divisor-minimal recurring class has eventually consecutive successors (G3), and
  these are terms; infinitely many are coprime to P. Correct.
- (ii) T_X exists because classes < X are finitely many, each visited finitely often. Correct.
- (iii) Step 1': for a class s, the visits after T_X to subclasses of s advance K(s) by exactly 1 each
  (G1). A visit to s itself outputs K(s), a term after T_X, so its class is >= X, i.e. the output is
  not in A_X = {m : g(m) < X}. Hence every element of A_X in (K_{T_X}(s), K_{T_X}(s) + H'] is passed
  at a PROPER-subclass visit. Density: {m : g(m) = s0} = s0·{u : (u,P) = 1} has phi(P) elements per
  period s0·P, so an interval of length H contains >= delta H/s0 - phi(P) of them; summing over
  s0 < X gives >= d_X H - n_X phi(P), d_X = delta·sum_{s0<X} 1/s0 -> delta·zeta_S(1) = 1. Then
  h_X(s) <= (1/d_X - 1) Pi_X(s) + n_X phi(P)/d_X. Correct; finiteness by induction (classes < X
  have h_X = 0).
- (iv) Step 2: for a finite divisor-closed D, sum_{s in D} Pi_X(s)/s <= (zeta_S(1) - 1) sum_{s' in D}
  h_X(s')/s' (each s' in D, s = s' t). With kappa_X (zeta_S(1) - 1) < 1 the bound on sum_D h_X/s is
  uniform in D, so sum_s h_X(s)/s < inf and sum_s U_X(s)/s = zeta_S(1) sum h_X/s < inf; hence
  U_X(s)/s -> 0. Correct.
- (v) Step 3: a(n+1) = K_n(s) <= K_{T_X}(s) + U_X(s) <= T_X + 1 + U_X(s) for s = g(a(n)), n > T_X;
  g(a(n+1)) <= a(n+1); classes tend to infinity (each finitely often, finitely many below any bound);
  eventually g(a(n+1)) <= (2/3) g(a(n)) for ALL large n — an infinite strictly decreasing sequence of
  positive integers. Correct.
- Thm 3.2 borderline S = {2}: y from class 2^c satisfies y <= T + 2^c < 2^{c+1} once 2^c > T, so
  v_2(y) <= c; eventually nonincreasing class index contradicts finiteness. Correct (superseded).
- §3.4 abstract criterion (A) tightness, (B) summable up-sets, (C) size: the proof is verbatim under
  these; the diagnosis that divisibility fails (A) completely (injective class map) and (B)+(C) by a
  logarithm is correct.
No gaps found. This also answers the project's S = {2,3} question and my §20.5-20.6: by Thm 3.3
(any finite initial history realises any state (A, o, s) of the closed class system), EVERY orbit of the
closed proj_{2,3} class dynamics reaches class 1. The mechanism that breaks the saturating tower schedule
(4.1: ratio P/phi(P) = 3) is the BOOTSTRAPPED forbidden set: after T_X landings avoid all classes < X,
whose density d_X -> 1, so kappa_X -> 0; with zeta_S(1) < inf Step 2 closes. My tower/lattice models used
only the fixed forbidden set (coprime to P), hence saturated.

21.1 (Transfer attempt to the original; my addition, with the gap located.) In the original under CF,
    the forbidden set for late landings also grows: by the height theorem (03 2.2) values with Omega < K
    stop after some T_K, and by Theorem A a term v with successor w has Omega(v) log Omega(v) >~ log w.
    At counter scale y the set {Omega < K} has density -> 1 only if K >> log log y. Theorem A forces
    Omega(late terms) >~ log L / log log L with L the tail minimum, so the forbidden density at scale y
    tends to 1 provided log L / log log L >> log log y, i.e. the tail minimum is not too small compared
    with the counters (log L >~ (log log y)^{1+eps}). Even granting kappa -> 0, the original fails
    Step 2 by zeta(1) = inf: with weights s^{-sigma}, Step 2 needs sigma > 1 + O(kappa) while Step 3
    needs sigma <= 1, and the best one gets is F(n+1) <= F(n)^{1+o(1)} eventually — no contradiction.
    So both (A) and (B)/(C) must be repaired for the original; (A) can be partly repaired by the
    Omega-bootstrap (conditional on a tail-minimum growth rate), (B)/(C) not at all by these means.

## 22. Provable deterministic cousins; second-order readings; transfer of 05 Thm 3.3

22.1 (Cousins: carrier at the first occurrence of a bulk value y >= T0 only; true rule elsewhere;
    compute/t2/cousins.c, T0 = 100; values at 1e7, true sequence m3 = 18679, m4/m3 = .836,
    m5/m3 = .763, m6/m3 = .714, X_f/M = 5.31, max/M = 23.7.)
       (a) Y = k, the index of this bulk discovery: m3 = 18675, m4/m3 = .820, m5/m3 = .735,
           m6/m3 = .684, X_f/M = 5.61, max/M = 23.6   — faithful within ~4%, PROVABLE (22.2).
       (b) Y = n (time):            m3 = 14812, m4/m3 = 1.52 (!), X_f/M = 6.52 — not faithful; not provable.
       (c) Y = #{seen values < y}:  m3 = 19077, m4/m3 = .805, X_f/M = 5.26 — faithful-ish; not provable.
       (d) Y = y + (n mod 2):       m3 = 18527, m4/m3 = .838, X_f/M = 5.63 — faithful; not provable.
22.2 THEOREM D (deterministic, provable cousin). Fix T0 >= 4. Define F(0) = 1 and, for n >= 0:
    if F(n) >= T0 and n is the first occurrence of F(n), let k = number of n' <= n that are first
    occurrences of values >= T0, and F(n+1) = #{j <= n : F(j) = 1, or F(j) = F(n), or F(j) | k with
    1 < F(j) < k and F(j) != F(n)}; otherwise F(n+1) = #{j <= n : F(j) | F(n)}. Then every positive
    integer occurs.
    Proof. (i) F(1) = 1, F(2) = 2, F(3) = 3 as in the true sequence (all small); every count includes the
    two 1s and the index n itself (F(n) >= 2), so F(n) >= 3 for n >= 3 and 1 occurs exactly twice.
    (ii) At re-occurrences the true rule applies, and the true counter c_n(v) is nondecreasing in n and
    increases by 1 at each occurrence of v, so the successors of v at its 2nd, 3rd, ... occurrences are
    distinct values; hence occ_{N-1}(v) <= D_N + 1 and N <= D_N (D_N + 1): D_N -> inf, so there are
    infinitely many first occurrences of values >= T0, and k runs through EVERY positive integer.
    (iii) When k is prime there is no d with d | k, 1 < d < k, so F(n+1) = 2 + 1 = 3. Infinitely many
    primes k give infinitely many 3s.
    (iv) 3 < T0 follows the true rule: the m-th occurrence of 3 is followed by 2 + m. So every integer
    >= 3 occurs; 1 and 2 occur at the start. ∎
    What makes it provable: the carrier at discoveries is an ODOMETER (k steps through every integer),
    decoupled from the discovered value. In the true rule the carrier is the discovered value itself;
    the true rule does contain odometers (3: m -> m+2; primes; 4) but they only produce VALUES, never a 3;
    a 3 needs the carrier at a discovery to be prime, and the only handle on the arithmetic of the
    discovered values is the counter mechanism, which (19-20) is statistically indifferent to it.
22.3 (Second-order readings; verdict: no unconditional bound on 3-gaps.) During a prime-free stretch
    (no new prime, so occ(3) = M frozen; 3 occurs only after new primes) the counters with controlled
    readings are: the odometers (primes q: m+2; 4: m+3) whose readings stay <= max_q occ(q) + 3, and the
    3-TOWER 9, 27, ...: the readings of 9 are 2 + M + occ(9), consecutive during the stretch; those of
    27 are 2 + M + occ(9) + occ(27), consecutive except for jumps at occurrences of 9; etc. Every other
    value has a proper divisor (a prime q != 3, or 2q, ...) that keeps occurring during the stretch, so
    its readings are not controlled. All controlled readings lie in (M+2, M + 2 + occ(9) + ...], which is
    inside the SEEN region as long as these multiplicities are < X_f - M (data: X_f ~ 7M, occ(9) ~ 0.63M):
    they hit primes, but SEEN primes, which produce no 3. A controlled reading reaches an unseen prime only
    if 9 (say) occurs >~ X_f - M + gap times within one stretch. So the hierarchy gives "during a
    prime-free stretch, occ(9) grows by < X_f - M + G" — an upper bound in terms of X_f, not M, and X_f
    has no upper bound in terms of M (only X_f >= M + 3). Pair counting inside the stretch (N <= D^2) is
    satisfied by revisits plus composite discoveries. Exact obstruction: the only counters whose readings
    are arithmetically controlled live below the frontier; discoveries (the only source of new primes)
    are bulk readings with uncontrolled arithmetic. An unconditional bound on 3-gaps would need X_f = O(M)
    together with a controlled counter of multiplicity >~ X_f — neither is available (and the data show
    occ(9) << X_f).
22.4 (Transfer of 05 Thm 3.3 to the true sequence; exact break point.) Under CF let P be as in 3.4.
    Thm 3.3 needs (ii): "every class s0 = g_P(value) is visited only finitely often", from which late
    landings avoid {m : g_P(m) < X} (density -> 1). In proj_S this follows from (i) because the counter
    depends only on the class, so a recurring class has eventually consecutive readings. In the true
    sequence a class s0 is the infinite union of the values s0·u (u coprime to P; under CF every prime
    factor of u is a non-value), each with its OWN counter 2 + sum over value-divisors of s0·u; a class
    can recur through infinitely many distinct values, each occurring finitely often, with no counter
    recurring. So "g_P(F(n)) -> inf" is NOT derivable: the transfer breaks at step (ii). Even if it held
    (kappa -> 0 for the true sequence), Step 2 lives on the full divisor lattice (counters of s0·u involve
    the non-P-smooth divisors a·b, b | u), not on the finite P-smooth lattice, and fails by zeta(1) = inf
    as in 21.1. Both (A) and (B)/(C) of 05 §3.4 fail for the true rule; the break is at (ii) first.

## 23. The transfer pushed through: two unconditional theorems and the reduction to the tail minimum

Notation: occ_N, D_N as before; tau = divisor function; all statements for N >= N_0.

23.1 THEOREM E (unconditional "small-mass dichotomy"). Let 0 < eps < 1/6, delta > 0 with
    6 eps + 2 delta < 1. For all large N at least one holds:
      (I)  #{n <= N : F(n) <= N^{1-eps}} >= N/4;
      (II) some value d < N^{1-2eps} has occ_N(d) >= N^{1-eps-delta}.
    Proof. Suppose (I) fails; put V = N^{1-eps} and B = {n <= N-1 : F(n+1) > V}; then
    #([0,N-1] \ B) < N/4 + 1. For n in B: F(n+1) = sum_{d | F(n)} occ_n(d) > V and tau(F(n)) <= N^delta
    (F(n) <= N+1, N large), so some d | F(n) has occ_N(d) >= occ_n(d) > N^{1-eps-delta}. Let
    Hv = {d : occ_N(d) > N^{1-eps-delta}}; |Hv| <= (N+1)/N^{1-eps-delta}. Suppose also (II) fails: every
    d in Hv is >= N^{1-2eps}. Then F(n) = d k with k = F(n)/d <= (N+1)/N^{1-2eps}, so F(n) lies in
    H' = {d k : d in Hv, k <= 2N^{2eps}}, |H'| <= 4 N^{3eps+delta}. Let B2 = {n : n, n+1 in B}:
    |B2| >= N/2 - 3, and for n in B2 both F(n) and F(n+1) lie in H'. The pairs (F(n), F(n+1)) are
    pairwise distinct (U7), so N/2 - 3 <= |H'|^2 <= 16 N^{6eps+2delta} < N/2 - 3 for large N.
    Contradiction. ∎
    Interpretation: a sequence of length N cannot keep almost all of its terms above N^{1-eps} unless a
    small value (< N^{1-2eps}) is extremely frequent. In the real sequence both (I) and (II) hold
    (10% of terms <= 1024; occ(3) = N/(log N)^{4+o(1)}).
23.2 Forbidden sets with uniform interval density (elementary lemma). Let K = K(N) with
    K >= 1000 log log N, Phi = {m : Omega(m) < K}. Every interval I in [1, N+1] with |I| >= N^{0.01}
    contains >= (1 - eta_N)|I| elements of Phi, eta_N = O((log N)^{-1.3}).
    Proof. If Omega(m) >= K and k = floor(K/200), the product d of the k smallest prime factors of m
    (with multiplicity) divides m, has Omega(d) = k and d <= m^{k/K} <= (N+1)^{0.005}. So
    #{m in I : Omega(m) >= K} <= sum_{d <= 2N^{0.005}, Omega(d) = k} (|I|/d + 1)
    <= |I| sum_{Omega(d)=k} 1/d + 2N^{0.005}. Rankin with z = 1.9: sum_{d<=N, Omega(d)=k} 1/d
    <= z^{-k} prod_{p<=N} (1 - z/p)^{-1} <= C z^{-k} (log N)^{1.9}; with k >= 5 log log N this is
    O((log N)^{1.9 - 5 log 1.9}) = O((log N)^{-1.3}); and 2N^{0.005} <= |I| N^{-0.005}. ∎
23.3 THEOREM F (unconditional). For all large N,
       #{ n in (N^{0.8}, N] : Omega(F(n)) < 1000 log log N } >= N^{0.1}.
    Proof. Suppose not for some large N; T = N^{0.8}, K = 1000 log log N, X = number of exceptional
    n in (T, N] (Omega(F(n)) < K), X < N^{0.1}. For a value v let h(v) = #occurrences in (T, N],
    P(v) = sum_{e | v, 1 < e < v} h(e), and x(v) = #exceptional terms among the successors of v's
    occurrences in (T, N] (sum_v x(v) <= X + 1, the +1 for F(N+1)).
    Step 1 (U11 with the forbidden set Phi). In (T, N] the counter of v moves through the interval
    J_v = (c_T(v), c_N(v)] of length h(v) + P(v) <= N+1, one integer per visit to a divisor of v. A visit
    to v itself outputs a term at time <= N+1, which lies outside Phi unless exceptional. If
    |J_v| < N^{0.01} then h(v) < N^{0.01}; otherwise by 23.2 at most eta|J_v| + x(v) visits to v land in
    J_v \ Phi... precisely: #(Phi ∩ J_v) >= (1-eta)|J_v| and those integers are reached at proper-divisor
    visits or at the x(v) exceptional own visits, so (1-eta)(h + P) <= P + x(v). Hence in all cases
       h(v) <= kappa P(v) + E + 2 x(v),   kappa = eta/(1-eta) -> 0,   E = N^{0.01}.
    Step 2 (solving the recursion; the Dirichlet-series detour is slack — §28 L7 replaces it by the
    one-line weighted sum with weights 1/v). Let Gamma(1) = 1, Gamma(w) = kappa sum_{u | w, u < w} Gamma(u)
    (weighted chains); by induction h(v) <= sum_{u | v} (E + 2x(u)) Gamma(v/u). The Dirichlet series of
    Gamma is 1/(1 - kappa(zeta(s) - 1)); with sigma = 1 + 4 kappa, kappa(zeta(sigma) - 1) <= 1/2 for small
    kappa, so sum_{w <= W} Gamma(w) <= 2 zeta(sigma) W^sigma = N^{o(1)} W for W <= N+1 (kappa log N =
    O((log N)^{1/2})). Hence for V <= N:
       sum_{v<=V} h(v) <= sum_{u<=V} (E + 2x(u)) sum_{w<=V/u} Gamma(w) <= N^{o(1)} (E V + X V),
       h(d) <= sum_{u|d} (E + 2x(u)) Gamma(d/u) <= N^{o(1)} (E + X) d.
    Step 3 (Theorem E with eps = 0.15, delta = 0.01). (I): #{n <= N : F(n) <= N^{0.85}} <= T +
    sum_{v <= N^{0.85}} h(v) <= N^{0.8} + N^{0.1+0.85+o(1)} < N/4. (II): for d < N^{0.7},
    occ_N(d) <= T + h(d) <= N^{0.8} + N^{0.1+0.7+o(1)} < N^{0.84}. Both fail: contradiction. ∎
    (Constants are far from optimal; the content is "terms of non-normal-order size Omega < C log log n
    keep appearing at a polynomial rate". In practice the threshold 1000 log log N exceeds log_2 N, so the
    theorem is asymptotic only.)
23.4 COROLLARY (the counterexample must be in the slow regime). If not every integer occurs, then for
    all large T the tail minimum L(T) = min_{n >= T} F(n) satisfies
       L(T) <= exp( C (log log T)(log log log T) ) = (log T)^{C log log log T}.
    Proof. Under CF, Theorem A gives, for n > T': Omega(F(n)) log Omega(F(n)) >= (1 - o(1)) log F(n+1)
    >= (1 - o(1)) log L(T'). Theorem F with T' = N^{0.8} supplies n in (T', N] with Omega(F(n)) < 1000
    log log N; hence log L(N^{0.8}) <= (1 + o(1)) 1000 log log N · log(1000 log log N). ∎
23.5 (The conditional statement asked for, precisely.) Hypothesis H: for infinitely many T,
    L(T) > (log T)^{C0 log log log T} (C0 the constant of 23.4). Then every positive integer occurs.
    (This is the contrapositive of 23.4.) So the whole problem is reduced to: under CF, the tail minimum
    cannot stay quasi-polylogarithmically small forever. In 03's language this is ruling out the SLOW
    regime with an explicit rate; the FAST regime is now closed unconditionally by 23.3-23.4 (no Prop 2.10
    hypothesis on H_T needed).
23.6 (Adversarial check of the route; why the lattice meta-verdict 9.2 is not violated.) The new input
    is NOT a sharper lattice recursion: it is (a) a forbidden set of density -> 1 at every scale <= N with
    uniform short-interval control (23.2), coming from a hypothesis on Omega of ALL terms in a window,
    and (b) the pair-injectivity count of Theorem E, which uses the ORDER of the sequence (consecutive
    pairs). 9.2 says a recursion with fixed kappa > 0 plus the one-step bound cannot force boundedness;
    here kappa -> 0 is combined with a global time-budget/pair count, not with the one-step bound.
    Checked failure modes: (i) the additive error E = N^{0.01} and the exceptional set X propagate along
    divisor chains with weight Gamma, whose summatory function is W^{1+o(1)} — included; (ii) the early
    part (before T) contributes at most T = N^{0.8} occurrences — included; (iii) the final reading
    F(N+1) is outside the window — +1 in x; (iv) counters exceed N+1? No: c_N(v) <= N+1; (v) tau(F(n))
    <= N^{delta} uses F(n) <= n+1.
23.7 (What is known about the slow regime.) Under CF: L(T) -> inf (dichotomy), L(T) <= (log T)^{O(logloglog T)}
    (23.4), and 03 Prop 2.9: m_{i+1} <= tau_{i-1} + P along the tail-minimum chain (upper bounds only).
    No LOWER bound on the growth of L is known; a lower bound of the form L(T) >= (log T)^{omega(T)} with
    omega -> inf faster than logloglog would finish the problem. Late terms near L are values whose
    predecessor u has total divisor count c(u) ~ L while u >= L — "poor" values; the poverty lemma
    (03 2.1) says each poverty level is realised by finitely many values, without rate. A quantitative
    poverty lemma (how many values w can have Q(w) <= B, as a function of B and time) is the natural
    next target.

## 24. The slow regime: first analysis (towards a lower bound on the tail minimum)

24.1 (Quantitative poverty lemma, unconditional.) For every B:
       #{ values w >= 3 : Q_first(w) <= B } <= N_tot(B + 3) := sum_{b <= B+3} m(b),
    where Q_first(w) = occurrences of proper divisors > 1 of w before w's first occurrence. (The first
    occurrence of w is followed by 3 + Q_first(w) <= B + 3, at distinct times.) At finite N the same holds
    with occ_N. Under CF N_tot(B) < inf, but by Theorem E N_tot(V) >= V^{1.19} for arbitrarily large V.
24.2 (Why the slow regime is self-consistent at the level of single values.) Under CF every value is
    m0·r with m0 in the finite set M of minimal values (m(m0) <= J) and r arbitrary; every prime outside
    Q is a non-value. Late terms of the form u = m0·r with r composed of non-value primes have
    c(u) = 2 + occ(m0) + sum_{r' | r, r' > 1} occ(m0 r') — they are "poor" (small counter) exactly when
    the values m0 r' (r' | r) are rare. Such u produce small successors and keep the tail minimum low.
    Constraint: each poverty level B is realised by at most N_tot(B+3) first occurrences (24.1), so poor
    late terms must come from RE-occurrences or from first occurrences at ever higher poverty levels; the
    tail minimum L(T) is the poverty level that is still active after T. A lower bound on L(T) therefore
    needs an upper bound on how long a fixed poverty level can stay active, i.e. on the lifetime of small
    values: L(T) <= (log T)^{C log log log T} (23.4) says that under CF some value of size <= (log T)^{C...}
    still occurs after time T — values must live for times exp(L^{1/C'}) at least.
24.3 (Verdict for now.) I have no argument bounding the lifetime of a small value from above. The natural
    tool would be the counter-visit identity for the value itself (its own counter grows by 1 at each of
    its occurrences and at each occurrence of its divisors): a value w that still occurs after time T has
    counter c_T(w) >= occ_T(w), and its successors after T are >= c_T(w) + 1 — so a long-lived small value
    produces LARGE successors, which is fine; nothing forces it to die. The slow regime therefore needs a
    new idea: e.g. show that the values of size ~L that occur after T must have predecessors with counter
    exactly ~L, i.e. very poor predecessors, and bound the supply of very poor late terms via Theorem F's
    window counting (poor terms have few divisor occurrences, hence their own counters are small, hence
    they are "small" in the counter sense) — not yet done.

## 25. Review of 05 Theorem 3.5 (infinite S, sum 1/p < inf); the divergent side; remark on the counting idea

25.1 VERDICT on 05 Thm 3.5: CORRECT; one step should be written out.
    - delta_S > 0, zeta_S(1) = 1/delta_S, natural density of S-free integers = delta_S (truncation + the
      tail sum_{p in S, p > y} 1/p): correct. A_X = disjoint union over S-smooth s0 < X of s0·(S-free),
      density d_X = delta_S sum_{s0<X} 1/s0 -> 1: correct (g(m) determines s0, so the union is disjoint).
    - Uniformity (the point raised): for every eps > 0 there is Y_0 with #(A_X ∩ [1,Y]) >= (d_X - eps)Y for
      Y >= Y_0. The counter interval is (K, K+H] with K = K_{T_X}(s) <= T_X + 1 FOR EVERY s (a counter at
      time T is at most T+1). If K + H >= Y_0: #(A_X ∩ (K, K+H]) >= (d_X - eps)(K + H) - K >= (d_X - eps)H
      - (T_X + 1). If K + H < Y_0: h(s) <= H < Y_0. Hence h(s) <= (1/(d_X - eps) - 1) Pi(s) + C_eps with
      C_eps = max(Y_0, (T_X+1)/(d_X - eps)), independent of s. So the o(H) error is harmless because it is
      absorbed for H >= Y_0 and the start is uniformly bounded; no rate in the density is needed. The text
      "d_X H - (T_X+1) - o(H), uniformly in s" is correct if read this way; I recommend writing the eps/Y_0
      split explicitly.
    - Step (i): a divisor-minimal recurring class has eventually ALL successors consecutive (an infinite
      run), and S-free integers have positive density, so infinitely many are hit. Correct.
    - Steps 2, 3: unchanged; classes below X are finitely many even for infinite S. Correct.
    Simplification (my addition): T_X can be removed altogether. Count the outputs that land in A_X as
    exceptions: an output in A_X is a visit to a class < X, so the total number of exceptions is
    E_X = sum_{s0 < X} m(s0) < inf under the no-renewal hypothesis. Step 1 becomes h(s) <= kappa_X Pi(s) +
    C + x(s) with sum_s x(s) = E_X (start K = 0), Step 2 gives sum_s h(s)/s <= (C zeta_S + E_X)/(1 -
    kappa_X(zeta_S - 1)), Step 3 unchanged. The proof then uses only multiplicities, never a freezing time.
25.2 (The divergent side: effective bootstrap; verdict.) Let S be infinite with sum_{p in S} 1/p = inf,
    g(x) = sum_{p in S, p <= x} 1/p -> inf, delta(y) = prod_{p in S, p <= y}(1 - 1/p) ~ e^{-g(y)},
    zeta(y) = 1/delta(y). At counter scale y the time-free Step 1 (25.1) needs the forbidden set
    A_X = {m : g_S(m) < X} to have density >= 1 - kappa in [1, y] with kappa (zeta(y) - 1) <= 1/2. Since
    1 - d_X(y) = delta(y) sum_{s0 >= X} 1/s0, this means tau_X(y) := sum_{s0 >= X, S_y-smooth} 1/s0 <= 1/2
    (up to constants). The mass of the classes p·(...) with p in S ∩ (X, y] alone is about
    zeta(y)·sum_{p in S ∩ (X,y]} 1/p, so one needs
          e^{g(y)} (g(y) - g(X)) <~ 1/2.                                                   (*)
    Step 2 then needs the exception count E_X(y) = #{terms up to the horizon with class < X} to be
    small compared with the left side of Step 2, and Step 3 needs it to be finite/bounded in the limit.
    (a) REGULAR divergent S (g increasing regularly, e.g. g(x) ~ log log log x): (*) forces
        g(y) - g(X) <= e^{-g(y)}/2, i.e. X >= y^{c} with c = exp(-e^{-g(y)}/2 ...) -> 1 (for
        g ~ logloglog: log(1/c) <= 1/4, c >= 0.78). But the counters at time n are <= n+1 (so y ~ n) and the
        terms around time n have classes up to n: classes below n^{0.78} are certainly NOT frozen at time ~n,
        and E_X is of order n, not bounded. The scheme FAILS for every regular divergent S, however thin.
    (b) LACUNARY divergent S (primes of S in clusters [y_k, y_k^e] with sum 1/p ~ 1 per cluster and
        y_{k+1} >> y_k^{O(k)}): between clusters g is constant, (*) holds with X = X_k = y_k^{O(k)} (classes
        made of cluster primes), and X_k << y for y in the gap. Here classes below X_k could be frozen
        long before the counters cross the next cluster. The proof would need a FINITE-HORIZON version of
        Steps 2-3 that reaches a contradiction inside one gap, before the counters reach y_{k+1}; the
        infinite-time size argument (U(s)/s -> 0, classes -> inf) is not available at a finite horizon.
        Open; this is the precise frontier on the divergent side.
    So the distance to the original (S = all primes, g(y) = log log y + O(1)) is measured by (*): the
    method needs the reciprocal mass of S between the frozen scale X and the counter scale y to be
    <= e^{-g(y)}, i.e. exponentially small in the accumulated mass; for all primes this would need
    log log y - log log X <= 1/(2 e^{gamma} log y), i.e. X >= y^{1 - O(1/log y)}: hopeless.
25.3 (Remark on the project's counting idea (3).) YES — and it is now a theorem without the "kappa -> 0"
    premise being needed as an assumption: CF + "sum_{v <= V} m(v) <= V^{1+o(1)}" contradicts the
    small-mass dichotomy (Theorem E, 23.1: either a quarter of the first N terms are <= N^{1-eps}, or a
    value < N^{1-2eps} occurs >= N^{1-eps-delta} times; otherwise the consecutive pairs live in a set of
    size N^{3eps+delta}, contradicting pair injectivity). And kappa -> 0 is DERIVED in 23.3 from a
    hypothesis on Omega of all terms in a window, which turns into Theorem F and Corollary 23.4 (CF forces
    the tail minimum below (log T)^{C log log log T}). The divisor-pair formulation and the consecutive-
    pair formulation are equivalent here; the pair-injectivity version is the one that closes.

## 26. A first theorem on the divergent side (diagonal construction)

26.1 THEOREM G. There is a set S of primes with sum_{p in S} 1/p = inf — indeed with
    limsup_{x -> inf} (sum_{p in S, p <= x} 1/p) / log log x = 1 — such that proj_S satisfies the conjecture
    (infinitely many S-free terms; every positive integer appears).
    Proof. Two facts. (a) For every n, a(n) <= max(seed, n+1) (a count over n+1 indices). Hence if
    S ∩ [1, Y) = S' ∩ [1, Y), then proj_S and proj_{S'} (same seed) coincide up to time Y - 2: all terms
    are < Y, and g_S(m) = g_{S'}(m) for m < Y. (b) 05 Thm 3.3: for a FINITE set S' every seed gives
    infinitely many S'-free terms.
    Construction: S_0 = {} , t_0 = 0, z_0 = 2. Given the finite set S_k (all elements < z_k) and a time t_k,
    the sequence proj_{S_k} has an S_k-free term at some time u_k > t_k (by (b)). Choose
    y_{k+1} > max(u_k + 2, z_k, seed) and z_{k+1} with sum_{p prime, y_{k+1} <= p <= z_{k+1}} 1/p >=
    log log z_{k+1} - log log y_{k+1} - 1 >= (1 - 1/k) log log z_{k+1} (possible since log log z grows
    without bound), and put S_{k+1} = S_k ∪ {primes in [y_{k+1}, z_{k+1}]}, t_{k+1} = u_k + 1.
    Let S = union S_k. Then S ∩ [1, y_{k+1}) = S_k, so proj_S coincides with proj_{S_k} up to time
    y_{k+1} - 2 > u_k; its term at time u_k is < y_{k+1}, S_k-free, hence S-free. So proj_S has S-free terms at
    the infinitely many times u_k, and by 05 Lemma 3.1 (valid for every S) every positive integer appears.
    The reciprocal sum of S up to z_{k+1} is >= (1 - 1/k) log log z_{k+1}. ∎
26.2 (Meaning.) Divergence of sum 1/p is NOT by itself the obstruction, nor is "S contains all primes on
    arbitrarily long stretches": S may agree with the set of all primes on [y_k, z_k] with log log z_k /
    log log y_k -> inf. What the construction exploits is the GAPS (y_{k+1} can be taken as large as the
    finite-S theorem requires), i.e. that at every time the relevant set S ∩ [1, n] is a finite set whose own
    renewal has had time to happen. The original (S = all primes) has no gaps; between the frontier scale
    and the counter scale there are always new primes. This is the same diagnosis as (*) in 25.2, now with a
    theorem on the divergent side showing exactly that the method needs gaps. The construction is
    ineffective (u_k comes from the ineffective Thm 3.3), so S is not explicit; an EXPLICIT lacunary S would
    need an effective renewal time for proj_{S_k} (finite-horizon Steps 2-3).

## 27. SELF-CONTAINED PROOF THAT EVERY POSITIVE INTEGER OCCURS (Theorem E + Lemma 23.2 + Theorem F + Theorem A)
(Coordinator's observation, re-derived and checked by me; to be refereed independently and formalised.
Everything below is elementary. Notation: occ_n(d) = #{j <= n : F(j) = d}, c_n(x) = #{j <= n : F(j) | x}
for every integer x >= 1; F(n+1) = c_n(F(n)). "Large N" means N >= N_0 for an absolute N_0 (in step 5 N_0
may depend on the constant J of the hypothetical counterexample).)

STEP 0 (basic facts, all proved in §2 / Lean Basic).
 (F1) F(0) = F(1) = 1, F(2) = 2, F(n) >= 3 for n >= 3; 1 occurs exactly twice; F(n) <= n + 1.
 (F2) For every x the counter c_n(x) is nondecreasing in n and c_{n}(x) - c_{n-1}(x) = [F(n) | x].
 (F3) Pair injectivity: if F(a) = F(b), a < b, then F(b+1) > F(a+1); hence the pairs (F(n), F(n+1)) are
      pairwise distinct.
 (F4) tau(m) <= m^{o(1)}; tau(m) <= 2^{Omega(m)}.

STEP 1 (Theorem E, unconditional). For large N at least one holds:
 (I) #{n <= N : F(n) <= N^{0.85}} >= N/4;  (II) some d < N^{0.7} has occ_N(d) > N^{0.84}.
 Proof: as 23.1 with eps = 0.15, delta = 0.01: if both fail, with B = {1 <= n <= N-1 : F(n+1) > N^{0.85}}
 (|[1,N-1] \ B| < N/4), each F(n), n in B, has a divisor d with occ_N(d) > N^{0.85}/tau(F(n)) >= N^{0.84}
 (F4, F(n) <= N); there are <= 2N^{0.16} such d, all >= N^{0.7} (not II), so F(n) = dk with k <= 2N^{0.3},
 F(n) in a set H' of size <= 4N^{0.46}; for the >= N/2 - 3 indices n with n, n+1 in B both F(n), F(n+1)
 lie in H', and by F3 N/2 - 3 <= 16 N^{0.92}: false for large N. ∎

STEP 2 (Lemma 23.2, unconditional, elementary). K = K_N := ceil(1000 log log N),
 Phi = {m : Omega(m) < K}. Every interval I in [1, N+1] with |I| >= N^{0.01} satisfies
 #(I \ Phi) <= eta_N |I|, eta_N := C (log N)^{-1.3} + N^{-0.005} -> 0.
 Proof: 23.2 (smallest-prime-factors divisor d <= (N+1)^{0.005} with Omega(d) = floor(K/200); Rankin with
 z = 1.9). ∎

STEP 3 (Theorem F, unconditional). For large N:
  X_N := #{n in (N^{0.8}, N] : Omega(F(n)) < K_N} >= N^{0.1}.
 Proof: 23.3 (Step 1 = counter-visit identity on J_v = (c_T(v), c_N(v)] subset [1, N+1] with Step 2,
 giving h(v) <= kappa P(v) + N^{0.01} + 2x(v), kappa = eta/(1-eta); Step 2 = weighted divisor chains,
 sum_{w<=W} Gamma(w) <= 3W; Step 3 = both (I) and (II) of STEP 1 fail if X_N < N^{0.1}). ∎

STEP 4 (Theorem A, under the hypothesis CF "some positive integer never occurs"). There is J >= 1
 (depending only on the sequence, i.e. on the hypothetical counterexample) such that for every v >= 2
 the TOTAL multiplicity satisfies m(v) <= h_J(v) := sum_{t>=1} J^t f_t(v) <= W (J W)^W, W = Omega(v)
 (f_t = number of ordered factorizations into t factors >= 2), and consequently for every n >= 1 with
 x = F(n):  F(n+1) = 2 + sum_{d | x, d > 1} occ_n(d) <= 2 + 2^{Omega(x)} Omega(x) (J Omega(x))^{Omega(x)}.
 Proof: §3 (3.1-3.4): M finite, every value shares a prime with P, runs of consecutive successors < j(P),
 m(v) <= J(1 + P(v)), induction. [Lean: TheoremA.lean, occ_le_pow / theoremA.] ∎

STEP 5 (contradiction). Assume CF; J as in Step 4. Let N be large and V_N := 2 + 2^K K (JK)^K with
 K = K_N; log V_N = O(K log K) = O(log log N · log log log N).
 (a) By STEP 3 there are at least N^{0.1} indices n in (N^{0.8}, N] with Omega(F(n)) < K; for each, STEP 4
     gives F(n+1) <= V_N. The times n + 1 are distinct, so the values <= V_N occur at least N^{0.1} times
     in total.
 (b) By STEP 4, the total number of occurrences (over ALL time) of values <= V_N is at most
     (with the Lean form: 2 + V_N (2 J V_N)^{log_2 V_N} = exp(O(log^2 V_N)) = exp(O(K^4)); with K as in
     §28 (K = O(log log N)) this is N^{o(1)} as well; on paper:)
     2 + 1 + sum_{3 <= v <= V_N} m(v) <= 3 + V_N max_{v <= V_N} h_J(v) <= 3 + V_N (L (J L)^L),
     L = log_2 V_N, i.e. exp(O(log V_N · log log V_N)) = exp(O(log log N (log log log N)^2)) = N^{o(1)}.
 (a) and (b) contradict each other for large N. Hence CF is false: EVERY POSITIVE INTEGER OCCURS. ∎

WHERE EACH FACT IS USED / CHECKS (answers to the project's questions):
 (1) J depends only on the hypothetical counterexample (the finite set of minimal values), not on N.
 (2) X_N >= N^{0.1} is a genuine power: in STEP 3 the exceptions x(v) enter additively and propagate along
     divisor chains with weight Gamma, whose summatory function is <= 3W; X < N^{0.1} makes both
     alternatives of STEP 1 fail with room (N^{0.95} < N/4 and 7N^{0.8} < N^{0.84}).
 (3) Index shifts: counters up to time N are <= N+1 (F1), so J_v lies in [1, N+1]; a visit of v at time
     t in (T, N] outputs F(t+1), and t+1 <= N+1; the single output at time N+1 is the "+1" in x.
 (4) No hidden CF/tail-minimum use: STEPS 1-3 use only F1-F4 and elementary number theory (Rankin,
     Mertens); CF enters only in STEP 4. The tail minimum is not used at all (23.4 was a weaker
     consequence: one small term instead of N^{0.1}).
 (5) Numerical test of the core counting inequality of STEP 3 (#(J_v ∩ Phi) <= P(v) + x(v) + 1 for
     every value v) on the real prefix, compute/t2/step1test.py: (N, T, K) = (1e6, 1e5, 3), (1e6, 2e5, 2),
     (2e6, 5e5, 4): 0 violations among 32,399 / 32,399 / 56,415 values. STEP 1 is checked by its
     own proof (pair injectivity is verified to 1e9 in 02 §4).
 Caveats: N_0 is astronomically large (1000 log log N must be < log_2 N; the absolute constants in
 STEP 2 and STEP 3 and the J-dependence in STEP 5), so nothing is checkable numerically at the level of the
 final contradiction; the proof is purely asymptotic. It must be refereed independently line by line
 (especially STEP 3, Steps 1-2 of 23.3, and the induction h(v) <= sum_{u|v} a(u) Gamma(v/u)) and
 formalised before it is trusted.

27.1 (THE PARAMETERS ACTUALLY USED IN LEAN — use these in the paper.) With L = floor(log_2 N) and all
 divisions floor divisions (lean/FactorCounting/NT/Sizes.lean, NT/Density.lean):
   T = 2^{floor(4L/5)} (~N^0.8), V = 2^{floor(17L/20)} (~N^0.85, the "small value" threshold of E(I)),
   Hh = 2^{floor(21L/25)} (~N^0.84, the heavy-multiplicity threshold of E(II)), D = 2^{floor(7L/10)}
   (~N^0.7, the small-value bound of E(II)), tau_m = 2^{floor(L/200)} (divisor bound, ~N^0.005),
   E = Ed N = 2^{floor(L/100)} (~N^0.01, short-interval threshold), b = 2^{floor(L/10)} (~N^0.1, the count
   in Theorem F), eta = 1/(4(L+1)), K = Kd N = 200 * 40 * floor(log_2 L) (~8000 log_2 log_2 N, the Omega
   threshold; j = 40 floor(log_2 L) smallest prime factors in the density lemma, d^200 <= m).
 Machine-checked pieces (all no sorry, axioms propext/Classical.choice/Quot.sound):
   STEP 1 (Theorem E): SmallMass.lean; STEP 2 (density): NT/Rankin, NT/ChebyshevSum, NT/Density
   (density_eventually), NT/SmallDivisor (combinatorial core, notes/07), NT/DensityWindow (windowDensity_bridge);
   STEP 3 (Theorem F): WindowCounter (L6, counter-visit with exceptions), WeightedSum (L7), TheoremF
   (theoremF_core), NT/Sizes (sizes_eventually), NT/DivisorBound (L2); STEP 4: TheoremA (occ_le_pow,
   theoremA); STEP 5: MainOfF (main_of_F), NT/Growth (hgrow_Kd); assembly: Final.lean (the theory notes).
 Differences from the text of §27: (a) Theorem A is used in the Lean form occ_N(v) <= (2 J tau(v))^{Omega(v)}
 (V_N = exp(O(K^2)), total exp(O(K^4)) = exp(O((log log N)^4)) = N^{o(1)}); (b) the Omega threshold is
 K ~ 8000 log log N instead of 1000 log log N (only the constants in 23.2 change: Rankin with z = 3/2 and the
 Chebyshev bound sum_{p<=2^m} 1/p <= 4 H_m from primorial <= 4^n, no Mertens); (c) the chain solution of
 23.3 Step 2 is replaced by the weighted-sum lemma (§28 L7).

## 28. BLUEPRINT: elementary, Lean-oriented version of §27

**AGREED DENSITY STATEMENT (machine-checked, lean/FactorCounting/NT/Density.lean, no sorry; axioms propext,
Classical.choice, Quot.sound):**

    def jd (N : ℕ) : ℕ := 40 * Nat.log 2 (Nat.log 2 N)
    def Kd (N : ℕ) : ℕ := 200 * jd N
    def Ed (N : ℕ) : ℕ := 2 ^ (Nat.log 2 N / 100)
    theorem density_eventually : ∃ N₀, ∀ N, N₀ ≤ N → ∀ a L : ℕ, a + L ≤ N + 1 → Ed N ≤ L →
      4 * (Nat.log 2 N + 1) * ((Finset.Ioc a (a + L)).filter (fun m => Kd N ≤ Ω m)).card ≤ L

(N₀ = 2^4000.) PARAMETER CHANGE vs. the text below: K = Kd N ≈ 8000 log2 log2 N (j = 40 log2 log2 N),
not (log N)^{1/5}; then (3/2)^j ≥ (log2 N / 2)^{23} is polynomial bookkeeping, and the closing comparison
Bd J K < N^{0.1} still holds eventually (Bd = exp(O(K^4)) = exp(O((log log N)^4))). Supporting files:
NT/Rankin.lean (rankin), NT/ChebyshevSum.lean (cheb_block, recip_sum_le, euler_prod_le). The L4/L5 text
below is superseded by these files.

Changes w.r.t. §27: (a) the Dirichlet series for Gamma is replaced by a one-line weighted-sum lemma (L7);
(b) the density lemma needs only a CRUDE prime-reciprocal bound (Chebyshev-type, from primorial <= 4^n),
made possible by taking K = floor((log N)^{1/5}) instead of 1000 log log N (the closing step tolerates
K up to (log N)^{1/4-}); (c) every "for large N" is an explicit numerical hypothesis H1-H6 on N, each of
which holds for all large N.

Parameters (N >= 3, logs natural): T = floor(N^{4/5}), E = ceil(N^{1/100}), K = floor((log N)^{1/5}),
j = floor(K/200), D = floor((N+1)^{1/200}), z = 3/2, X_N = #{n : T < n <= N, Omega(F n) < K}.
eta := R + 2D/E with R := sum_{2 <= d <= D, Omega(d) = j} 1/d;  kappa := eta/(1 - eta).

Lean-library names in brackets (lean/FactorCounting): F, occ, D (= counter c), F_succ_sum, D_succ, F_le,
occ_one, pair_injective (Distinct.lean), counter_hit_exists/unique/value (Counter.lean), occ_le_pow and
theoremA (TheoremA.lean), TheoremF / Bd / main_of_F (MainOfF.lean).

L1 [existing] F n <= n+1; F(n+1) = sum_{d | F n} occ n d; D(n+1) x = D n x + [F(n+1) | x];
   occ n 1 = 2 for n >= 1; pairs (F n, F(n+1)) injective; counter_hit_* (each integer y with
   D s v < y <= D N v equals D t v for exactly one t in (s, N] with F t | v; if F t = v then F(t+1) = D t v).
L2 (divisor bound) For 0 < delta: tau(m) <= C(delta) m^delta, C(delta) = prod_{p < 2^{1/delta}} max_a (a+1)/p^{a delta}.
   H1: tau(m) <= N^{1/100} for all m <= N+1.  [elementary; may exist in Mathlib as Nat.card_divisors_le_*]
L3 (Theorem E) Under H1 and H2: 16 (4 N^{0.46})^2 ... precisely H2: 64 N^{0.92} + 3 < N/2 and N^{0.84} >= 2:
   either #{n <= N : F n <= N^{0.85}} >= N/4, or exists d < N^{0.7} with occ N d > N^{0.84}.
   Proof §27 STEP 1 / 23.1 (uses L1 pair_injective, F_succ_sum, F_le, H1).
L4 (prime input, the ONLY analytic number theory) (a) Chebyshev: sum_{p <= x} 1/p <= 4 log log x + C0 for
   x >= 3 [from primorial <= 4^n (Nat.primorial_le_4_pow): theta(x) <= x log 4, then dyadic blocks
   sum_{p in (2^k, 2^{k+1}]} 1/p <= (theta(2^{k+1})/(k log 2))/2^k <= 4/k]. (b) Rankin: for
   1 < z < 2, sum_{d <= D, Omega(d) = j} 1/d <= z^{-j} prod_{p <= D} (1 - z/p)^{-1} and
   prod_{p<=D}(1 - z/p)^{-1} <= C1 exp(z sum_{p<=D} 1/p) (C1 absorbs p = 2, 3 and the quadratic terms).
   Hence R <= C2 (3/2)^{-j} (log N)^{6}. H3: eta (1 + log(N+1)) <= 1/4 (true for large N since
   (3/2)^{-j} = exp(-c (log N)^{1/5}) and D/E <= N^{-1/200}).
L5 (density lemma) For every interval I subset [1, N+1] with |I| >= E: #{m in I : Omega(m) >= K} <= eta |I|.
   Proof: m with Omega(m) >= K is divisible by d = product of its j smallest prime factors (with
   multiplicity), Omega(d) = j, d <= m^{j/K} <= D (geometric-mean inequality); the number of multiples of d
   in I is <= |I|/d + 1; sum over d <= D gives <= R|I| + D <= eta|I| (as |I| >= E).
L6 (Step 1: counter-visit with exceptions; unconditional) Let T < N, v >= 2, h(v) = occ N v - occ T v,
   P(v) = sum_{e | v, 1 < e < v} h(e), x(v) = #{t in (T, N] : F t = v, Omega(F(t+1)) < K}. Then
   #{y in (D T v, D N v] : Omega(y) < K} <= P(v) + x(v), and D N v - D T v = h(v) + P(v)
   (counter_hit_*, D_succ; F t != 1 for t >= 2). With L5: if h(v) + P(v) >= E then
   (1 - eta)(h + P) <= P + x, so h(v) <= kappa P(v) + 2 x(v); in all cases h(v) <= kappa P(v) + E + 2 x(v).
   Also sum_v x(v) <= X_N + 1 (each exceptional time t+1 in (T+1, N+1] has the unique predecessor F t).
L7 (weighted-sum lemma; replaces the Dirichlet series) Let W >= 2, kappa >= 0 with kappa log W <= 1/2, and
   h, a : [2, W] -> R_{>=0} with h(v) <= kappa sum_{e | v, 1<e<v} h(e) + a(v). Then
   S := sum_{v<=W} h(v)/v <= 2 sum_{v<=W} a(v)/v.
   Proof: sum_v (1/v) sum_{e | v, e<v} h(e) = sum_e (h(e)/e) sum_{t >= 2, et <= W} 1/t <= (log W) S
   (sum_{t=2}^{W} 1/t <= log W); so S <= kappa (log W) S + A. ∎
L8 (Theorem F, elementary) Under H1-H6 with H4: 1 + N^{0.8} + 2 N^{0.85} (E (1 + log(N+1)) + 2N^{0.1} + 2)
   < N/4, H5: 1 + N^{0.8} + 2 N^{0.7} (E (1 + log(N+1)) + 2N^{0.1} + 2) <= N^{0.84}:
   X_N >= N^{0.1}.
   Proof: if X_N < N^{0.1}, apply L6 to all v <= N+1 (all values of F on [0, N+1] are <= N+1), a(v) =
   E + 2x(v); L7 with W = N+1 (H3 gives kappa log W <= 1/2): S <= 2(E(1 + log(N+1)) + 2(X_N + 1)).
   Then sum_{v <= V} h(v) <= V S and h(d) <= d S. Counting: #{n <= N : F n <= N^{0.85}} <= (T + 1) +
   sum_{v<=N^{0.85}} h(v) < N/4 (H4); for d < N^{0.7}: occ N d <= (T+1) + h(d) <= N^{0.84} (H5). This
   contradicts L3. ∎
L9 (closing; under NotH2) [MainOfF.main_of_F] occ_le_pow + theoremA: for n with Omega(F n) < K,
   F(n+1) <= V := 2 + 2^K (2J 2^K)^K; total occurrences of values <= V are <= Bd J K = 2 + V(2JV)^{log_2 V}
   = exp(O(K^4)) = exp(O((log N)^{4/5})). H6(J): Bd J K < N^{0.1}. L8 gives >= N^{0.1} occurrences of
   values <= V by time N+1. Contradiction; so NotH2 is false, and main_iff_H2 gives Main. ∎
Dependency order for formalisation: L1 (done) -> L2 -> L3 ; L4(a) -> L4(b) -> L5 ; L1 + L5 -> L6 ; L7 (pure
real-analysis lemma, independent) ; L3 + L6 + L7 -> L8 ; L8 + TheoremA -> L9 (MainOfF skeleton exists).
Each Hi is an explicit inequality in N (and J for H6) that holds for all large N; for Lean, prove
"eventually" via Asymptotics/Filter.Tendsto or by explicit monotone bounds.

28.1 Stress tests (compute/t2/stress.py; random instances, not the real prefix):
   - L7 on random nonnegative h, a on [2, W] (W <= 400) satisfying the recursion near equality: see output
     line "weighted-sum lemma violations".
   - L5's divisor trick (m with Omega >= K has a divisor with Omega = j and d <= m^{j/K}) on 2e5 random
     m <= 1e9 and random (K, j): "divisor-trick violations".
   - L5's counting inequality on random intervals (x <= 1e6, |I| <= 3000, K <= 8): "interval-count
     violations".
   - L6 on the real prefix: 0 violations (§27 (5)).
   Results: weighted-sum lemma violations 0; divisor-trick violations 0; interval-count violations 0.

28.2 (Which relatives does the chain settle? Consistency check.) The chain uses five ingredients:
   (R1) successor = sum of occurrence counts over the DOWN-SET of the current term, with down-sets of size
        N^{o(1)} (Theorem E needs tau(F(n)) <= N^{delta});
   (R2) pair injectivity and (R3) unit-step counters — automatic for every reflexive counting rule (05 G1-G2);
   (R4) a family Phi of "low-height" elements of density 1 - o(1/log N) in every interval of length N^{c}
        (L5), whose members have small down-sets (tau <= 2^K);
   (R5) an A-analogue under the negation: multiplicities quasi-polynomial in the size, so that low-height
        terms have small successors and small values are rare in total.
   - Variants where the conjecture-analogue is FALSE (05 §1.2: ">=", "multiples"): the counts run over
     UP-sets (infinite), (R1) fails, Theorem E does not apply. No false "proof". Consistent.
   - Chain (N, <=): down-set of v has size v, (R1) fails. (Statement true there for other reasons.)
   - gcd > 1: down-set = all multiples of a prime factor, (R1) fails.
   - proj_S: (R1) holds formally (class divisors) but class occupations are huge (class 1 has positive
     density), so Theorem E's alternative (II) holds trivially and gives nothing; proj_S needs 05's own
     argument (already proved for finite S and convergent S).
   - Shift-h rules (19.5): (R1)-(R4) hold with tau(y+h) and Phi' = {y : Omega(y+h) < K}; (R5) requires a
     Theorem-A analogue for the shift rule (minimal values / confinement / run bound), which has NOT been
     derived — the confinement 3.1 ("every value shares a prime with P") has no evident analogue. Open.
   - Theorem D cousin: (R5) would need the A-analogue too; D is anyway proved directly.
   Conclusion: the chain is specific to rules with small down-sets AND a rigid confinement under the
   negation (3.1 + Jacobsthal). No relative was found where it would "prove" something false; the
   relatives where the conclusion is known to be false all violate (R1).

## 29. Cross-check of the two independent paper drafts (08a = theorist, draft 1 of 08_paper = notes/05)

Each row compares the two drafts for one item and records how it was resolved against the Lean files.
Verdict: NO mathematical discrepancy. All differences are presentational or concern precision, and each is
resolved in favour of the Lean statement.

| item | 08a (theorist) | draft 1 (variants) | Lean | resolution |
|---|---|---|---|---|
| run bound | occ_b(v)+1 < occ_a(v)+P | F(b+1)-F(a+1) <= P-2, at most P-1 occurrences | `run_bound`, `occ_run_bound` (both forms) | equivalent; keep both |
| multiplicity recursion | E_N(v) = sum over proper divisors >1 of occ_N(d) | E_N(v) = #{j <= N : F(j) \| v, 1 < F(j) < v} | `occ_le_mul` (count form) | identical quantities |
| Theorem E, the set H' | cofactor 1 <= k <= (N+1)/D | 0 <= k <= (N+1)/D | `smallMass` uses (N+1)/D + 1 choices | same bound Q |
| Theorem E, #B_2 | (N-1) - 2s > N/2 - 1 | same | `smallMass` | identical |
| Rankin proof | induction over primes | "expand the product" (infinite series) | `rankin`: induction | induction (complete, finite) |
| small divisor | geometric mean, d^K <= m^j | matching 199 factors, d^200 <= m | both (`exists_small_divisor`, `NT.small_divisor`) | explicit chain written out |
| density lemma | explicit N >= 2^4000, 4(L+1)·count <= L' | "for all large N", count <= eta·Lambda | `density_eventually` (explicit), `windowDensity_bridge` | explicit form |
| density, step "2^{l+1} > log2 N" | uses L < 2^{t+1} | uses 2^{l+1} > log2 N | — | both true (2^{l+1} >= L+1 > log2 N) |
| divisor-bound exponent | k = 400 | k = 401 | `tau_pow_le` (any k) | either works; k = 400 kept |
| kappa·Hs bound | Hs <= L+1, 2 eta (L+1) = 1/2 | 2 eta (1 + log(N+1)) <= 1/2 | `eta_eventually`, `Hs_le` | same inequality |
| sizes (Lemma 8.2) | sketch | O(.)-sketch | `sizes_eventually` | now written in full in 08_paper Lemma 8.2 (thresholds L >= 107/110/150 plus the divisor bound) |
| scope | pointer only | full §8 | — | pointer to 08b |

## 30. Referee report on notes/08b_scope.md (draft 1, notes/05)

Method: I derived each item before reading the text (class-form Theorem A, E, F, closing step; the rad
renewal; the depth-k ball version; the Omega-world prime-gap version; the tree), then compared line by line.

(1) THEOREM S (general class maps): CORRECT.
  - Counter-hypothesis NoRec = every class is visited finitely often. Hence T_1 (the last class-1 visit)
    and A = co_inf(1) exist.
  - Where (C1) g(m) | m is used: 2.2 (a minimal class m | c | a(n), so a(n) ≡ 1 mod P is impossible);
    2.6 step 2 (a heavy class c | g(a(n)) | a(n), and tau(g(a(n))) <= tau(a(n))); 2.7/2.8 (non-low means
    Omega(g(y)) >= K, which implies Omega(y) >= K, so the density lemma for integers applies); 2.5(b)
    (a(n) <= V implies g(a(n)) <= V).
  - Where (C2) is used: nowhere essentially. 1 is always a class, because g(1) | 1. The counter of a class c
    only involves visited classes dividing c, and the induction in 2.4 only uses tau(c) <= tau(v) and
    Omega(c) < Omega(v) for c | v. REMARK (not a gap): Theorem S holds for every g with g(m) | m.
    Suggest stating (C2) as optional, or saying where it is used.
  - Lines checked:
    - 2.1: first visit after T_1 outputs A + 1, so the value A + 1 recurs.
    - 2.2: divisor-minimal visited class.
    - 2.3: run length = |I| <= P - 1.
    - 2.4: T_1 + 1 + J(1 + A + Pi) <= J(C_0' + Pi), and the induction is fine.
    - 2.5(a)(b).
    - 2.6: 0 ∉ B, and a(1) = 1.
    - 2.7(a)-(d).
    - 2.8: a(v) = kappa h(1) + E + 2x(v); S <= 2(E Hs + X/2 + X + 1) <= S_b; the extra X in (I) and (II)
      is harmless for X < b.
    - 2.4 conclusion: log V* = O(K^2 + log(C_0' J)), total exp(O(K^4)).
  - Exclusion of the false worlds: the tree, ">=", "multiples" and the Omega-world are not of the form
    g(a(j)) | g(a(n)) with g(m) | m. (C1) fails, or the relation is not a class-divisibility relation.
    So Theorem S cannot be applied to them. Consistent.
(2) S.1 (proj_S, S != all primes): CORRECT. Powers of p ∉ S have class 1, so class 1 recurs; then 1.1(e).
    S.2 (rad): CORRECT.
    - Class 1 = {1}; 1 occurs exactly twice.
    - The first visit to class p outputs co(1) + co(p) = 2 + 1 = 3.
    - Visits to class 3 = {3^j} output 2 + k, so every integer >= 3 occurs.
    S.3 (depth-k): CORRECT as stated ("some value recurs; every sufficiently large integer occurs").
    - The framework applies with balls B(v) in place of subclasses. Unit steps, pair injectivity and freeze
      only need reflexivity.
    - Descent through ball elements gives a minimal divisor, hence confinement.
    - |B(v)| <= tau(v) and ball elements have smaller Omega, so 2.4 holds.
    - A heavy ball element divides the term, so 2.6 holds.
    - (WS) holds with a subset of the proper divisors, since the hypothesis of the weighted-sum lemma is
      monotone in the sum.
    - Meaning of "NoRec forbids 1 recurring": in this world a first visit of a minimal value w with
      Omega(w) > k outputs 1 (1 is not in B(w)), so 1 CAN recur. The proof argues by contradiction from NoRec
      (every value, 1 included, finitely often). Under NoRec both outputs 1 and occ(1)+1 have finite
      multiplicity, so there are finitely many minimal values. Correct; suggest rewording to "Under NoRec, the
      value 1 occurs finitely often (it may recur in this world, but NoRec includes it)".
(3) PROPOSITION Omega: CORRECT.
    - Runs of level-k successors after T_p are consecutive composites, so their length is < G.
    - Recursion co(k) <= T_p + 1 + (G+1)(1 + sum_{k'<k} co(k')) gives V <= C(G+2)^K.
    - Window sweep with exceptions <= V + 1.
    - Chain over <= log2(N+1) levels: (1+kappa)^{L+1} <= e^{1/2} <= 2, because kappa <= 1/(2(L+1)).
    - Final count N - N^{0.8} <= 2 log2(N+1)(E + 4V + 2) + V fails for V <= N^{0.9}.
    - Constant check: K <= 8000 log2 log2 N <= 11541 ln ln N + O(1), and 11600 · 5e-5 = 0.58 < 0.8. OK.
(4) THEOREM T (tree): CORRECT.
    - Step 3 needs t_{i+1} >= t_i + 2. This fails at most once, when the successor K'+i equals v*; write
      "for large i".
    - Step 4: the halving chain meets (K', min(z, K'+i)] in >= log2(min/(K'+1)) - 1 points. Every point is an
      ancestor of z that has already occurred.
    - Hence count(z_i) > v* once z_i and i exceed 2^{v*+2}(K'+1). The distinct z_i cannot all stay below.
    - Minimal values {2, 3}: correct.
(5) B1/B2: already refereed (§21, §25.1). The B2 interval statement is consistent with §25.1.
Summary: no gaps. Two presentational suggestions: (C2) is unnecessary for Theorem S; reword the S.3
remark on 1.

## 31. MathOverflow question (2) — the growth of M_n — and an EFFECTIVE version of the main theorem

Notation as in 08_paper. M_n = max_{j<n} F(j); m3(N) = occ_N(3); Lambda_T = lcm(2, 3, ..., T).

31.1 THEOREM H (localised confinement; effective recurrence of 3). Let T >= 3 and N > T, and suppose
    that no term equal to 3 occurs at a time in (T, N+1]. Then:
    (i)  for every t in (T, N]: F(t) is not ≡ 1 (mod Lambda_T);
    (ii) if T < a <= b <= N - 1, F(a) = F(b) = v, and no proper divisor > 1 of v occurs in (a, b], then v occurs
         at most Lambda_T - 1 times in [a, b];
    (iii) for every v >= 2 and every n in (T, N - 1]: occ_{(T,n]}(v) <= (2 Lambda_T tau(v))^{Omega(v)},
         where occ_{(T,n]} counts occurrences at times in (T, n];
    (iv) for every n in (T, N - 1] with Omega(F(n)) < K: F(n+1) <= V_T(K) := 2 + 2^K (T + 1 + (2 Lambda_T 2^K)^K);
    (v)  the number of times t in (T, N] with F(t) <= V is at most 1 + V (2 Lambda_T V)^{log_2 V} (for V >= 2).
    Proof.
    (i) Let t in (T, N] with F(t) >= 2. Among the values F(0), ..., F(t) that divide F(t) and are >= 2, choose
        w minimal for divisibility, with first occurrence t_w <= t. Then t_w >= 2, and before t_w no proper
        divisor > 1 of w occurred (it would be a smaller such value). Hence F(t_w + 1) = 3 (08_paper
        Lemma 3.2). Since t_w + 1 <= N + 1 and no 3 occurs in (T, N+1], we get t_w + 1 <= T, so
        w = F(t_w) <= t_w + 1 <= T. So w | Lambda_T and w | F(t), hence F(t) ≢ 1 (mod Lambda_T).
    (ii) As 08_paper Lemmas 3.5/3.6: the successors F(a+1), ..., F(b+1) are consecutive integers >= 3 at times
        in (T, N]. By (i), none of them is ≡ 1 (mod Lambda_T), so there are at most Lambda_T - 1 of them.
    (iii) As 08_paper Lemma 3.7 / Theorem 3.8 with J = Lambda_T - 1, restricted to the window (T, n]: the
        occurrences of v in (T, n] split into at most 1 + E_{(T,n]}(v) blocks, each of size <= Lambda_T - 1
        by (ii). Then strong induction on v, as in Theorem 3.8.
    (iv) F(n+1) = 2 + sum_{d | F(n), d > 1} occ_n(d). There are at most tau(F(n)) <= 2^{Omega(F(n))} < 2^K
        terms, and each is at most occ_T(d) + occ_{(T,n]}(d) <= T + 1 + (2 Lambda_T 2^K)^K, since
        tau(d) < 2^K and Omega(d) < K.
    (v) The value 1 does not occur after time 1. A value v in [2, V] occurs at most (2 Lambda_T V)^{log_2 V}
        times in (T, N-1] by (iii), since tau(v) <= V and Omega(v) <= log_2 V. Time N adds at most one. ∎
31.2 COROLLARY (effective recurrence of 3). Let N_F be the (explicit) threshold of Theorem F (08_paper
    Theorem 8.3: N >= 2^{4000} and the conditions of Lemma 8.2, the largest being
    (L+2)^{400·2^{400}} <= 2^{L - 401} with L = floor(log_2 N)). Put K = K_N = 8000 floor(log_2 log_2 N),
    lambda = log_2 V_T(K_N) and l_T = log_2 Lambda_T <= T log_2 T (sharper: l_T <= 2T + O(sqrt(T) log T), from
    theta(x) <= x log 4 and psi = sum_k theta(x^{1/k})). If N >= N_F, T_F := 2^{floor(4L/5)} >= T + 1 (for example
    N^{0.8} >= 4(T + 2)) and
        floor(L/10) >= lambda (2 + l_T + lambda) + 4,                                        (EFF)
    then 3 occurs at some time in (T, N+1].
    Proof. Otherwise Theorem H applies. Theorem F (unconditional) gives at least b_N = 2^{floor(L/10)} times
    n in (T_F, N] (T_F = 2^{floor(4L/5)} >= T + 1) with Omega(F(n)) < K. Discarding n = N leaves at least
    b_N - 1 distinct times n + 1 in (T, N] with F(n+1) <= V_T(K), by (iv). By (v) there are at most
    1 + V (2 Lambda_T V)^{lambda} <= 2^{lambda (2 + l_T + lambda) + 2} such times. Under (EFF) this is less than
    b_N - 1, a contradiction. ∎
    Size of (EFF): lambda <= K(K + l_T + 2) + log_2 T + 4, so (EFF) holds once
    log_2 N >= C (log log N)^2 (T log T)^2 (absolute C), i.e. for N >= Phi(T) := max(N_F, exp(C' T^2 (log T)^4));
    with the sharper l_T = O(T): Phi(T) = max(N_F, exp(C'' T^2 (log T)^2)). N_F dominates up to T ≈ 2^{200}.
31.3 COROLLARY (explicit bounds; answers "effective?" with YES, tower type). Let t_1 < t_2 < ... be the times
    at which 3 occurs. Then t_{i+1} <= Phi(t_i) + 1, with Phi(T) = max(N_F, exp(C' T^2 (log T)^4)). Since the
    i-th occurrence of 3 is followed by i + 2, the integer k >= 3 first occurs by time
    Phi^{(k-3)}(N_F) + O(1): an explicit iterated exponential (a tower of height about k over N_F). Since
    log* Phi(T) <= log* T + 2, this gives m3(N) >= (1/2 - o(1)) log* N - O(1) (corrected per referee), and
    M_n >= m3(n-1) + 2.
    REFEREE: notes/06, notes/06 Part 7 — CORRECT after fixes (a) T_F >= T+1 instead of N^{0.8} >= T+2, unused
    N >= 2T+4 dropped; (b) factor 1/2 in the log* bound; (c) optional sharper l_T. All applied above.
    REMARK for 08_paper §11.1: the ineffectivity there is that of the global argument (J depends on the
    counterexample). Localising the confinement to the window after the last 3 (Theorem H(i)) makes the proof
    effective, with tower-type bounds. The same localisation should apply to the prior proof (its q = lcm of the
    terms followed by 3 can be taken as Lambda_T).
31.4 (Question (2), growth of M_n: status.)
    (a) M_n >= n^{1/2 + delta}: NOT obtained. The pair-injectivity count (N <= D^2 <= M^2) is sharp for the
        abstract graph constraints. Every route I tried (counter mass sum_v c_T(v) = sum_j floor(Y/F(j)),
        divisor-pair sum, window inequality with forbidden set (Y, inf)) reproduces N <= Y^2 up to constants,
        because in a world with all terms <= Y the counters of the about Y values are all below Y and the
        only constraint is that each value occurs at most Y times. A proof needs to show that the values
        used heavily cannot all have few divisors: heavily used v need tau(v) <= Y^2/N (their counters exceed
        tau(v)·N/Y otherwise), while most integers <= Y have tau about (log Y)^{log 2}. This gives at best a
        polylogarithmic gain over sqrt(N), and only after controlling how many values are heavy. Open.
    (b) M_n >= n^{1-eps}: NOT obtained; it would need the analogue of (a) with a power of N.
    (c) Upper bound M_n = o(n): blocked. M_n >= m3 + 2, and any upper bound requires an upper bound on the
        multiplicity of the most frequent values, i.e. control of m3(N) from above (data: N/(log N)^4).
        Unconditionally F(n+1) <= 2 + tau(F(n)) max_d occ_n(d) is the only handle, and max_d occ_n(d) can be
        as large as n/(log n)^4 in the data.
    (d) Effective version: DONE (31.1-31.3), with tower-type bounds.

31.5 (Question (2), upper side: M_N = o(N)? Status after notes/05 §12, Theorems D3 and D.)
    Proved reductions:
    (R1) For every fixed z: if F(n+1) >= eps N with n <= N and N large, then x = F(n) has a divisor d > z with
         occ_N(d) >= (eps/2) N / tau(x) >= N^{1 - o(1)}.
         Proof: F(n+1) = sum_{d | x} occ_n(d). The divisors d <= z contribute at most
         sum_{v <= z} occ_N(v) = o(N) by Theorem D (finitely many v). The remaining >= (eps/2)N is spread over at
         most tau(x) <= N^{o(1)} divisors. ∎
    (R2) So "M_N >= eps N infinitely often" forces values d_N -> inf with occ_N(d_N) >= N^{1-o(1)}.
         Conversely, M_N = o(N) follows from either of:
         (U1) uniformly over x <= N + 1: sum_{d | x} occ_N(d) = o(N);
         (U2) a weighted uniform density bound occ_N(d) <= N·w(d) with sup_{x <= N+1} sum_{d | x, d > z} w(d) -> 0
              as z -> inf.
    Obstruction (precise):
    - Theorem D is per fixed v. Its density constant delta_z(v) ~ (log log z)^{v-3}/log z GROWS with v, so it
      says nothing about large v.
    - The data show that values just above any fixed z still have occ ~ c(v)·N/(log N)^4 = N^{1-o(1)}. So no
      bound of the form occ_N(v) <= N^{1-delta} for large v is true. Hence the tau(x)-pigeonhole (R1) cannot
      close by itself: x has up to N^{o(1)} divisors, each possibly carrying N/(log N)^4.
    - (U1) therefore needs the ARITHMETIC of x: an integer x <= N cannot be divisible by many values of large
      multiplicity at once, since their lcm divides x. In the data the heavy values are the small ones, with
      occ(v) ≈ c(v) m3 and c(v) slowly decreasing in v. So (U1) would follow from a profile bound
      occ_N(v) <= C·g(v)·N/(log N)^{a}, with sum_{d | x} g(d) = O((log N)^{a - eta}) uniformly in x <= N.
      Even the weakest such statement — max_v occ_N(v) = O(N/log N) uniformly in v, the uniform version of D3 —
      is open. D3's proof does not transfer: the predecessors of 3 are forced to be FIRST occurrences without
      seen divisors (rough numbers), while predecessors of a general v need only satisfy k + Q = v - 2.
    - (iii) M_N <= (1 - c) N: blocked by the same issue (it needs a uniform constant bound on the divisor mass
      of a single x).
    (iv) Lower side via density zero: N + 1 = sum_{v <= M_N} occ_N(v) <= M_N · max_v occ_N(v) gives only
      M_N >= N / max_v occ_N(v). With the unproved uniform bound O(N/log N) this would give M_N >~ log N,
      worse than sqrt N. Density-zero information cannot beat Bogdanov's bound without multiplicity bounds
      polynomially below N.
    Verdict: no new bound on M_N. The single missing ingredient on both sides is a UNIFORM multiplicity bound for
    large values. The most promising form is the uniform D3: max_{v >= 3} occ_N(v) <= C N/log N. It would give
    (U1) only with additional arithmetic of x, and it is itself open.

31.6 (Toward the uniform multiplicity bound (UM): max_v occ_N(v) = o(N), ideally O(N/log N).)
    Notation: for a value x first occurring at time t_x >= 2, Q_first(x) = number of occurrences, before t_x, of
    proper divisors > 1 of x; P_N(B) = #{ x : t_x <= N - 1, Q_first(x) <= B }.
    LEMMA U1 (predecessor reduction; unconditional, exact for v = 3). For v >= 3:
        occ_N(v) <= P_N(v - 3) + 3,   with equality-type identity occ_N(3) = P_N(0) + O(1).
    Proof. An occurrence of v at time t + 1 >= 3 has predecessor x = F(t) with c_t(x) = v. The predecessors of the
    occurrences of v are pairwise distinct (pair injectivity). The counter of x at its first occurrence is
    c_{t_x}(x) = 3 + Q_first(x) (Lemma 2.1(d), k = 1), and counters are nondecreasing, so 3 + Q_first(x) <= v. ∎
    So (UM) on the range v <= V is a statement about POOR first occurrences: P_N(V - 3) = o(N).
    LEMMA U2 (poverty and the frontier). Let y >= 2 and let T_y be the first time with X_f(T_y) > y (every integer in
    [1, y] has occurred). Then for every B:
        P_N(B) <= T_y + #{ x <= N + 1 : x has at most B prime factors p < y }.
    Proof. A first occurrence x at a time t >= T_y satisfies x >= X_f(t) > y, and every divisor d of x with
    2 <= d <= y is a proper divisor that occurred before t, so Q_first(x) >= #{prime p <= y : p | x}. ∎
    THEOREM U (effective uniform bound on a slowly growing range). With rho_B(y) = prod_{p<y}(1 - 1/p) · sum_{S ⊆
    primes < y, |S| <= B} prod_{p in S} 1/(p - 1) <= C (log log y + C)^B / log y (notes/05's delta), and T_y
    bounded by Corollary 31.3 (T_y <= Phi^{(y-3)}(N_F) + O(1), explicit):
        max_{3 <= v <= B + 3} occ_N(v) <= T_y + 3 + (N + 1) rho_B(y) + Pi_y,   Pi_y = prod_{p<y} p.
    [Referee fix (notes/05, notes/05 §18): the set {at most B primes < y divide x} is periodic mod Pi_y, so the
    error is <= Pi_y. The earlier 2^{pi(y)} was unjustified: inclusion-exclusion costs 2^{pi(y)} per pattern, times
    the number of patterns. Harmless for y <= log N.]
    Choosing y = y(N) with T_y + Pi_y <= N/log N (y about log* N) gives (UM) uniformly for
    3 <= v <= V(N), where V(N) is any function with (log log y(N))^{V(N)} = o(log y(N)) (V(N) about
    log log log* N / log log log log* N), with the (extremely weak) explicit rate occ_N(v) <= N (log y(N))^{-1+o(1)}.
    Proof. Lemma U1 + Lemma U2 + the periodic count (period Pi_y, error <= Pi_y). ∎
    THEOREM U' (post-§31.8' range; referee fix (2), notes/05 notes/05 §18). With y ≈ N^{c/log log N} from §31.8',
    Pi_y = e^{(1+o(1))y} is far larger than N, so the periodic count is useless. Use instead the sieve count of
    notes/05 notes/05 §17: uniformly for y <= X^{1/2},
        #{x <= X : at most B primes <= y divide x} << X sum_{j<=B} (log log y + C)^j/j! / log y + y (log X)^B.
    Then max_{3 <= v <= B+3} occ_N(v) <= N (log N)^{-1+o(1)} for B = o(log log N/log log log N), and
    <= N (log N)^{-1+c'+o(1)} at B = c' log log N/log log log N. For fixed v this is notes/05's D-eff2
    N (log log N)^{v-2}/log N: D-eff2 is the fixed-v case, U' the uniform case (same predecessors, frontier, sieve).
    STATUS: U1, U2 correct; Theorem U correct with fixes (1)-(2) [refereed, notes/05 notes/05 §18].
    (For v = 3 alone, notes/05's D3' is far stronger: occ_N(3) <= pi(N+1) + sqrt N + 1.)
    OBSTRUCTIONS.
    (O1) Large v. The constraint behind Lemma U1 is "x has at most v - 3 small divisors". It becomes vacuous once
         v exceeds the typical number of divisors of x below the frontier, about (log N)^{log 2} even with the
         true frontier X_f ~ N^{0.8}. So no argument of this type can bound occ_N(v) uniformly for
         v >= (log N)^{log 2 + eps}. Values that large need a different mechanism, which would have to say that
         v is rarely an OWN-visit reading of its predecessor's counter.
    (O2) Weak frontier. Unconditionally X_f(n) >= m3(n) + 3, and m3 is only known to be >= (1/2) log* n. With the
         true X_f (about n^{0.8}), Theorem U would hold for all v <= (log N)^{log 2 - eps} at rate about
         N (log log N)^{v-3}/log N. Proving X_f(n) >= n^{c} (or even >= exp((log n)^c)) unconditionally is open.
    (O3) "3 is the most frequent value" (which with D3' would give (UM) at strength O(N/log N)) is the comparison
         P_N(B) <= P_N(0) + (small) between poor first occurrences of different poverty levels. Lemma U1 only gives
         occ(v) <= P_N(v - 3), which is >= P_N(0) = occ(3). There is no injection from Q_first = B poor values
         into Q_first = 0 poor values. The data have P_N(1)/P_N(0) about 0.013 (the 2q-type E11 events, 10.4),
         but nothing structural forces it.
    (O4) Even (UM) at strength O(N/log N) does not give M_N = o(N). By (R1)/(U1) one needs
         sum_{d | x} occ_N(d) = o(N) uniformly in x <= N+1, i.e. a DECAY in d: occ_N(d) <= N/psi(d) with
         sum_{d|x} 1/psi(d) = o(log N) uniformly. Lemma U1 bounds occ_N(d) by P_N(d - 3), which INCREASES with d,
         so no decay can come from the predecessor reduction. The data (M_N ≈ 49·m3, i.e.
         sum_{d|x} occ(d)/m3 <= 49 even for highly composite x) show strong decay, so (O4) is about provability,
         not truth.
    See also notes/06 Part 8 (notes/06): 8.1, the exact visit-word identity (sharpens O3 into a composite-vs-prime
    comparison); 8.3, the rare-set lemma (the unconditional analogue of U1 + density); 8.4, M_N >= (N-2)/(S(N)-2).
    After §31.8' the range of Theorem U is 3 <= v <= c log log N/log log log N.
    Verdict: (UM) is proved only on a range v <= V(N) that tends to infinity (Theorem U, effective but very
    weak). The full (UM) is blocked by (O1) for large v and by (O3) for comparing small v. M_N = o(N) needs in
    addition the decay (O4).

31.7 (Sharper effective bound via a sieve: gaps T^{O(log log T)}, first occurrence of k doubly exponential.)
    Idea: in Theorem H, replace the run bound modulo Lambda_T (which costs J = Lambda_T ~ e^{T}) by the DENSITY of
    T-rough integers, as in C8/§8.2. That costs only kappa ~ e^gamma log T, plus an additive interval threshold.
    Input (standard sieve; Brun's sieve / Fundamental Lemma, e.g. Friedlander-Iwaniec, Opera de Cribro, Cor. 6.10):
    (FL) There are absolute u_0 and c_0 > 0 such that for T >= 2 and every interval I of length
         H >= T^{u_0}: #{m in I : m has no prime factor <= T} >= c_0 H / log T.
         Explicitly (per referee, notes/06 Part 9.1): the Fundamental Lemma with remainders |r_d| <= 1
         (Halberstam-Richert, Sieve Methods, Thm 2.5) gives #{m in I : (m, P(z)) = 1} = H·V(z)(1 + O(e^{-u})) + O(z^u),
         uniformly in the position of I. Fixing u_1 with the O(e^{-u_1}) term <= 1/2 gives (FL) with u_0 = u_1 + 2 and
         c_0 = (1/4)·inf_{z>=2} V(z) log z (positive by Mertens).
    THEOREM H'. Let T >= T_* (absolute) and suppose no 3 occurs at times in (T, N+1]. Put H_0 = T^{u_0} and
    kappa = log T / c_0. Then, for the window (T, N-1]:
    (i)  every term F(t), t in (T, N], has a prime factor <= T (Theorem H(i): its minimal seen divisor w <= T);
    (ii) h(v) := #{occurrences of v in (T, N-1]} <= kappa·P(v) + H_0, where P(v) counts occurrences in (T, N-1] of
         proper divisors > 1 of v;
    (iii) h(v) <= H_0 · sum_{t >= 1} kappa^t f_t(v) <= H_0 · W (kappa W)^W, W = Omega(v);
    (iv) if n in (T, N-1] and Omega(F(n)) < K, then F(n+1) <= V := 2 + 2^K (T + 1 + H_0 K (kappa K)^K);
    (v)  #{t in (T, N] : F(t) <= V} <= 1 + V·H_0·L (kappa L)^L, L = log_2 V.
    Proof. (i) is Theorem H(i): w <= T is a divisor >= 2, so F(t) has a prime factor <= T.
    (ii) The counter of v runs through the interval J_v = (c_T(v), c_{N-1}(v)] of length h + P, one integer per
        visit to a divisor of v. An own visit outputs a term at a time in (T, N], which by (i) is not T-rough. So
        every T-rough integer in J_v is passed at a proper-divisor visit. If h + P >= H_0, (FL) gives
        c_0 (h + P)/log T <= P, so h <= (log T/c_0) P = kappa P. Otherwise h <= H_0.
    (iii) Induction on v exactly as in 3.4 (the extremal solution of h <= kappa P + H_0 is H_0 times the weighted
        number of ordered factorizations), and f_t(v) <= t^{W}.
    (iv) F(n+1) = 2 + sum_{d | F(n), d > 1} occ_n(d) <= 2 + tau(F(n)) max_d (occ_T(d) + h(d)), with tau < 2^K and
        Omega(d) < K.
    (v) Values v in [2, V] have Omega(v) <= L, so h(v) <= H_0 L (kappa L)^L. Time N adds at most one. ∎
    COROLLARY 31.7a. With Theorem F (unconditional, threshold N_F), a 3 occurs in (T, N+1] as soon as N >= N_F,
    T_F >= T + 1 and floor(log_2 N / 10) >= log_2(2 + V H_0 L (kappa L)^L) + 1. Here
    log_2 V = O(log T + K log(K log T)) with K = K_N = O(log log N), so the condition holds once
    log N >= C (log T)(log log T) + C (log log N)^3, i.e. for N >= Psi(T) := max(N_F, T^{C log log T}).
    COROLLARY 31.7b. If t_1 < t_2 < ... are the times of 3, then t_{i+1} <= Psi(t_i) + 1. With
    a_i = log t_i this gives a_{i+1} <= C a_i log a_i beyond N_F, so a_i <= exp(C' i log i), that is
    t_i <= exp(exp(C' i log i)). Hence
       - every integer k first occurs by time exp(exp(C k log k)) (beyond the constant N_F);
       - m3(n) >= c log log n / log log log n;
       - X_f(n) >= c log log n / log log log n and M_n >= c log log n / log log log n (weak, but no longer log*).
    Status: REFEREED CORRECT (notes/06 notes/06 Part 9.1; notes/05 notes/05 §17), modulo the explicit (FL) above.
    Effect on (O2) of 31.6: the frontier is now X_f(n) >~ log log n/log log log n unconditionally. This improves
    the range of Theorem U accordingly: y(N) about log log N / log log log N, so V(N) about
    log log log N / log log log log N.

31.8 (Counting the 3s in a window: QUASI-POLYNOMIAL frontier X_f(n) >= n^{c / log log n}.)
    Observation: the confinement in Theorem H' survives a FEW 3s in the window, because each 3 adds at most one
    new minimal value, whose prime factors exceed T and remove little density.
    THEOREM H''. There are absolute constants c, C, T_* such that for T >= T_*, N >= Psi(T) := max(N_F, T^{C log log T}),
    and s := floor(c T / (log T · log_2 N)):
        the value 3 occurs MORE than s times at times in (T, N+1].
    Proof. Suppose at most s threes occur in (T, N+1].
    (i) Confinement. (Note, per both referees: the new minimal values need NOT be T-rough or > T; they avoid only
        SEEN values, and X_f(T) is far below T. A new minimal value with a prime factor <= T gives the term such a
        factor, so only the prime factors > T need excluding.) Let t in (T, N] with F(t) >= 2, and let w be the
        divisibility-minimal value >= 2 among F(0..t) dividing F(t). As in Theorem H(i), F(t_w + 1) = 3 with t_w + 1 <= N + 1. Either t_w + 1 <= T, and
        then w <= T; or t_w + 1 is one of the <= s times of a 3 in (T, N+1]. In the second case w is one of at most
        s "new minimal values" (distinct w give distinct times). Let Pnew be the set of prime factors > T of the
        new minimal values: #Pnew <= s log_2(N+1), every p in Pnew exceeds T, and
        sum_{p in Pnew} 1/p <= s log_2(N+1)/T <= 2c/log T.
        Conclusion: every term at a time in (T, N] has a prime factor <= T or in Pnew.
    (ii) Density of forbidden outputs. Call m "free" if it has no prime factor <= T and none in Pnew. Free
        integers are never terms in the window. In an interval I of length H >= H_0 := T^{u_0 + 1}, (FL) and a
        union bound give #free >= c_0 H/log T - sum_{p in Pnew} (H/p + 1) >= c_0 H/log T - 2cH/log T - s log_2(N+1)
        >= (c_0/2) H/log T, for c small enough (c <= c_0/8) and T >= T_*.
    (iii)-(v) are exactly as in Theorem H', with "T-rough" replaced by "free". Own visits of v output terms of the
        window, which are not free, so free integers in v's counter interval are passed at proper-divisor visits.
        This gives h(v) <= kappa P(v) + H_0 with kappa = 2 log T/c_0, then h(v) <= H_0 W (kappa W)^W, the
        successor bound V for low-Omega terms, and the count 1 + V H_0 L (kappa L)^L of window times with a term
        <= V.
    (vi) Closing. Theorem F at N gives >= 2^{floor(L_N/10)} - 1 window times with a term <= V. For
        N >= Psi(T) this exceeds the count of (v), exactly as in Corollary 31.7a, since the constants did not
        depend on s. Contradiction. ∎
    COROLLARY 31.8a (quasi-polynomial frontier; effective). For n >= n_0 (explicit beyond N_F):
        m3(n) >= n^{c' / log log n},   hence   X_f(n) >= m3(n-1) + 3 >= n^{c'/log log n},
    i.e. every integer k first occurs by time k^{C' log log k} (quasi-polynomial), and M_n >= n^{c'/log log n}.
    Proof. Given large n, choose T with Psi(T) = T^{C log log T} <= n (for n beyond N_F). Then
    log T >= log n/(2C log log n). By Theorem H'', m3(n) >= s >= c T/(log T log_2 n) = n^{(1 - o(1))/(2C log log n)}.
    The successors of the 3s are 3, 4, ..., m3 + 2, all values; so every integer <= m3(n-1) + 2 has occurred by
    time n. ∎
    REMARKS.
    - This is a big improvement over the tower (31.3) and over 31.7b (loglog n). a estimate in his
      message was right in spirit: the real gain came from COUNTING 3s (a positive-density version of "a 3 occurs")
      rather than from iterating the single-3 statement, which can never beat log log n (each step multiplies
      log T).
    - M_n >= n^{c/log log n} is still below Bogdanov's sqrt(n - 1). For question (2) the new information is
      about the frontier X_f, not about M_n.
    - Theorem U then covers 3 <= v <= c log log N / log log log N, with the rate occ_N(v) <= N (log N)^{-1+o(1)}
      (y about N^{c/log log N}, and T_y <= sqrt N).
    - (FL) is the only non-elementary input (Fundamental Lemma of the sieve). A Lean formalisation would need a
      formal Brun sieve.
    - Rank-lemma route : with forbidden density about 1/log T, the prior proof's weight bound has
      A about log T and its moment step gives B_A of size exp(exp(O((log A)^3))) = exp(exp(O((log log T)^3))),
      which is quasi-polynomial in T as well. Combined with the same 3-counting it should give a comparable
      result; not worked out.

    31.8' (CLEANER VERSION, following the project's formulation; supersedes the s of 31.8 by removing a log N factor.)
    Instead of excluding the prime factors of the new minimal values, exclude their MULTIPLES. Let w_1, ..., w_r be
    the new minimal values, i.e. those whose first occurrence t_w satisfies t_w + 1 in (T, N+1]. Each produces a 3
    at a distinct time, so r <= #(3s in (T, N+1]). Put
        R := { y : y is T-rough (no prime factor <= T) and no w_i divides y }.
    (1) No window term lies in R: the minimal seen divisor w of F(t), t in (T, N], has t_w + 1 <= T (then
        w <= T, so F(t) has a prime factor <= T) or w is some w_i (then w_i | F(t)). This holds at every time of the
        window, including times before some w_i has occurred, because R is defined with the final list.
    (2) Boundary: a 3 at time exactly T + 1 belongs to the window, and its w is one of the w_i. A w with
        t_w + 1 <= T satisfies w <= t_w + 1 <= T.
    (3) Density: only the T-rough w_i matter (the others have a prime factor <= T and are already excluded), and
        those exceed T. So in an interval of length H >= H_0 := max(T^{u_0}, 8 r log T / c_0):
        #R >= c_0 H/log T - sum_i (H/w_i + 1) >= c_0 H/log T - rH/T - r >= (c_0/2) H/log T
        whenever r <= c_0 T/(4 log T).
    (4) The interval threshold H_0 is internal to the window argument (it is not the E = N^{0.01} of Theorem F).
        H_0 <= T^{u_0 + 1}, so Psi(T) keeps its shape.
    THEOREM H'' (final form). For T >= T_* and N >= Psi(T) = max(N_F, T^{C log log T}): the number of 3s at times in
    (T, N+1] exceeds c_0 T/(4 log T). No 3 is needed at time T.
    COROLLARY (growth law). m3(N) >= c T/log T with T = Psi^{-1}(N), i.e. m3(N) >= N^{c/log log N}, and
    X_f(N) >= N^{c/log log N}. Every k first occurs by time k^{C log log k}. Effective; the only non-elementary
    input is (FL).
    REFEREED: CORRECT (notes/06, notes/06 Part 9.2-9.4; notes/05, notes/05 §17), both forms; (FL) made explicit
    above. Former request: especially (i), that new minimal values number at most s and their prime factors are
    > T, and (ii), the union bound with the >= c_0 H/log T sieve lower bound.

31.9 (Toward a POWER, m3(N) >= N^c: where T^{C log log T} comes from, and why this method stops there.)
    (1) The binding inequality. In the closing count of H'/H'', the number of window times with a term <= V is
        bounded by sum_{v <= V} h(v) with h(v) <= H_0 · sum_t kappa^t f_t(v) and kappa ≈ (2/c_0) log T. Here
        V >= T is unavoidable: the successor of a low-Omega term includes the pre-window occurrences
        occ_T(d) <= T + 1 of its divisors. So the values involved have depth Omega up to log_2 V >= log_2 T.
        Summing the extremal solution gives
            sum_{v <= V} sum_t kappa^t f_t(v) ≈ V^{rho_kappa},  zeta(rho_kappa) = 1 + 1/kappa,  rho_kappa ≈ log_2 kappa,
        which is exactly the meta-verdict 9.2/Prop 4.3 phenomenon, now with kappa ≈ log T. So the count is
        V^{Theta(log log T)} = T^{Theta(log log T)}, and comparing it with Theorem F's N^{0.1} forces
        log N >~ log T · log log T. The max-form bound L (kappa L)^L gives the same order. Changing K (the low-Omega
        threshold) only affects the lower-order term (log log N)^3. Removing the additive H_0 = T^{u_0} does not
        help either: the (kappa L)^L factor with L >= log_2 T remains.
    (2) Bypassing Theorem F inside the window, via the prior proof's route (rank lemma with forbidden set R,
        A ≈ (2/c_0) log T; prime-word weight W_A = A^Omega b(v); fractional moment; Bogdanov's sqrt N):
        - r ≈ log_2(4A) ≈ log log T and delta ≈ 1/(8 r^2) ≈ (log log T)^{-2};
        - Y with Y^delta >~ A/delta, so log Y ≈ (log log T)^3;
        - H_sigma ≈ exp(sqrt Y) = exp(exp((log log T)^3/2)), which is exp(T^{o(1)}), NOT polynomial;
        - B_A ≈ H_sigma^{O(1/delta)}, so the gap is about exp(exp((log log T)^3)), WORSE than T^{C log log T}.
        The triple-log exponent comes from the moment step's need to control rough parts above Y with a
        Y^{-delta} tail. A sharper moment computation would have to replace the prime-word weight b(v) (the
        Fubini-type growth) by something of size v^{O(1)}. That is the same obstruction as in (1).
        [notes/06, notes/06 Part 10(ii): a sharper split than the moment estimate gives
        max c <= M^{1 - 1/(2 (log log T)^2)} · T^{O(1)}. The tau(a) loss in the max step then forces
        log M >~ (log T)^{c log log T}, i.e. a gap exp((log T)^{c log log T}). That is better than
        exp(exp((log log T)^3)) but still far worse than T^{C log log T}.]
    (3) Bounded-depth alternative ("at most K prime factors > T"): the window recursion still runs over the full
        divisor lattice of values <= V, including their T-smooth parts of depth up to log_2 T. So the depth
        problem is in the smooth part, and the alternative does not avoid it.
        [notes/06, notes/06 Part 10(i), independent agreement: h(2^k) = B_0 (A+1)^k is the extremal solution of the
        recursion and is allowed by avoidance alone, so the abscissa is log_2(A+1). The rough part is cheap; the cost
        is entirely in the smooth part.]
    VERDICT. With any recursion of the form h <= kappa P + H_0, kappa ≈ log T, the method yields exactly
    Psi(T) = T^{Theta(log log T)}, hence m3(N) = N^{Theta-method(1/log log N)}. A power N^c would need either a
    forbidden density bounded below by a constant (impossible for rough sets: density ≈ 1/log T), or a
    multiplicity bound for values <= V of polynomial size V^{O(1)} uniformly in T (i.e. kappa-independent depth
    control). Neither is available.
    (4) Unconditional SANDWICH (all effective):
        N^{c/log log N} <= m3(N) <= pi(N+1) + sqrt(N) + 1
        (lower: §31.8', refereed; upper: notes/05's D3', Lean-checked as `occ_three_le'` in DensityThree.lean).
        Also X_f(N) >= m3(N-1) + 3 >= N^{c/log log N}. The truth in the data is m3 ≈ N/(log N)^4.
    (5) Data against the proved bounds (notes/02, notes/02 §21.1, n <= 1e9):
        - q(n)^2 > M_n at every n (q = least non-appeared prime, M = running max; ratio >= 33 for n >= 1000).
          So every composite <= M_n has an appeared prime factor at all times. This is the empirical form of the
          mechanism in Theorem H, holding globally rather than only in a 3-free window.
        - First appearances satisfy t(p) <= 14..219 p by decade (p < 4.96e6), and t(p) ≈ p (log p)^b with b <= 1.98.
          So the truth is t(k) ≈ k · polylog k, far below the proved k^{C log log k}. Caveat: at the frontier,
          N/X_f grows like (log N)^{2.5-2.8}, so the polylog exponent drifts upward slowly.

## 32. An ELEMENTARY sieve in place of (FL): design for a fully machine-checked H'' (2026-12-05)

32.1 (Elementary sieve; Brun's pure sieve with a Rankin tail.) Let z >= 2, m := log_2 z rounded up, Pz = primes
     <= z, V(z) = prod_{p in Pz} (1 - 1/p), and let I be any interval of H consecutive integers. For odd r:
        #{x in I : no p in Pz divides x} >= H (V(z) - tail_r) - #{S subset Pz : |S| <= r},
        tail_r := sum_{S subset Pz, |S| > r} 1/prod S.
     Proof.
     - For x in I, let w = #{p in Pz : p | x}. Then sum_{S subset Pz, |S| <= r, prod S | x} (-1)^{|S|}
       = sum_{j <= r} (-1)^j C(w, j). This is 1 if w = 0, and (-1)^r C(w-1, r) <= 0 if w >= 1 (r odd).
       (Induction on r with Pascal's rule.)
     - Summing over x in I and swapping the sums:
       #rough >= sum_{|S| <= r} (-1)^{|S|} #{x in I : prod S | x}, and #{x in I : d | x} = H/d + theta, |theta| <= 1.
     - sum_{|S| <= r} (-1)^{|S|}/prod S = V(z) - sum_{|S| > r} (-1)^{|S|}/prod S >= V(z) - tail_r. ∎
     Bounds, all from the existing NT/ChebyshevSum.euler_prod_le (prod_{p <= 2^m} p/(p - 3/2) <= 4 e^12 m^12):
     - V(z) >= 1/(4 e^12 m^12), since 1 - 1/p >= (p - 3/2)/p.
     - (Rankin) tail_r <= (2/3)^{r+1} sum_S (3/2)^{|S|}/prod S = (2/3)^{r+1} prod (1 + 3/(2p))
       <= (2/3)^{r+1} · 4 e^12 m^12.
     - #{S : |S| <= r} <= (z + 1)^r.
     Choose r odd with (2/3)^{r+1} <= 1/(32 e^24 m^24), i.e. r = O(log m) = O(log log z). Then tail_r <= V/2 and
        #rough >= H V(z)/4   for every interval of length H >= H_0(z) := 4 (z + 1)^r / V(z) = z^{O(log log z)}.
     This is (FL) with c_0/log T replaced by delta := 1/(16 e^12 m^12) (polylog instead of 1/log T), and the
     threshold T^{u_0} replaced by H_0 = T^{O(log log T)}.

32.2 (Rerun of §31.7-31.8' with delta = (log T)^{-12}/C and H_0 = T^{C log log T}.)
     - Free set: R = T-rough and not divisible by the new minimal values w_1..w_r (Localised.localised_count gives
       r <= #3s in (T, N+1], with each w_i > T and T-rough). For H >= H_0:
       #R in I >= H delta - r(H/T + 1) >= H delta/2, provided r <= delta T/4 and H_0 >= 4r/delta.
     - Window inequality (WindowCounter.window_hits with Phi := R; winX = 0 because successors are window terms,
       which are never in R): R-points of v's counter range are passed only at proper-divisor visits. So
       (delta/2)(h + P) <= P whenever h + P >= H_0, and h(v) <= kappa P(v) + H_0 with kappa = 2/delta.
     - Multiplicity: h(v) <= H_0 (A W)^W with W = Omega(v) and A = 4 kappa + 4. Proof by induction on W, using
       #{d | v : Omega(d) = j} <= C(W, j) and sum_{i >= 1} 1/(i! A^i) <= 2/A. This replaces the f_t(v) <= t^W
       ordered-factorization weight of §31.7(iii). The cruder (2 J tau)^Omega form of EffWindow would cost
       2^{W^2} = exp(L^2) and destroy the quasi-polynomial bound, so it cannot be reused here.
     - Successor of a low-Omega window term: F(n+1) <= V := 2 + 2^K (T + 1 + H_0 (A K)^K).
       L := log_2 V = O(log H_0 + K log(A K)) = O(log T log log T + K log K).
     - Window times with a term <= V: <= 1 + V H_0 (A L)^L, whose log is
       O(L log(A L)) = O(log T (log log T)^2 + K^2 log K).
     - Closing against Theorem F (theoremF_explicit: 2^{floor(log_2 N/10)} times in (0, N] with Omega < Kd N):
       contradiction once log N >= C log T (log log T)^2. So
          Psi(T) = T^{C (log log T)^2}   (instead of T^{C log log T}),
       and H'': more than delta T/4 = c T/(log T)^12 threes in (T, N+1] for N >= Psi(T).
     - Growth law (fully elementary): m3(N) >= N^{c/(log log N)^2}. Every k first occurs by k^{C (log log k)^2},
       and X_f(N) >= N^{c/(log log N)^2}. The loss against the (FL) version is one log log factor in the
       exponent. It comes from log H_0 = O(log T log log T) entering L.

32.3 (Lean plan.)
     Reused unchanged:
     - Localised.localised_count (the set W, |W| <= #3s);
     - WindowCounter.window_hits, window_length, winP_eq_sum;
     - Basic (F_succ_two_add, occ);
     - DensityThree.succ_three (counting 3s gives values);
     - Effective.theoremF_explicit (explicit Theorem F);
     - NT/ChebyshevSum.euler_prod_le, NT/Density.count_multiples.
     NOT reusable: EffWindow (modulus/run-bound form, and the (2J tau)^Omega weight is too weak; see 32.2).
     New files (announced):
     - NT/BrunSieve.lean (~350 lines): partial alternating binomial sum; Bonferroni count over subsets of Pz;
       the Rankin tail; V lower bound; the final "#rough >= H V/4 for H >= H_0".
     - EffDensity.lean (~450 lines): free-set density; h <= kappa P + H_0; multiplicity H_0 (A W)^W, with the
       C(W, j) divisor count via Multiset.powersetCard; successor bound; small-term count.
     - EffectiveQP.lean (~450 lines): closing with theoremF_explicit; growth comparison; H'' (count of 3s);
       corollaries for m3, X_f and first occurrence.
     Mathlib has no lower-bound sieve: SelbergSieve is an upper bound, and there is no Brun sieve. The Bonferroni
     step is short to do directly over Finset.powerset.
     Estimate: 1,200-1,500 lines.

32.4 (STATUS, 2026-12-05: DONE, machine-checked.)
     - NT/BrunSieve.lean: `brun_lower`.
     - EffDensity.lean: `free_count`, `winH_le`, `mult_of_rec`.
     - EffectiveQP.lean: `many_threes` (H'', elementary) and `m3_quasipoly`:
       for N >= 2^(2^1626+400) with log2 log2 N >= 40·2^33,
           2^(log2 N / (200000 (log2 log2 N + 1)^2)) < 2^(36 + 12 log2 log2 N) · m3(N+2).
     - So m3(N) >= N^{c/(log log N)^2}, with all constants explicit and no cited theorem.
     - About 1,190 lines; axioms propext, Classical.choice, Quot.sound.


32.5 (D-eff2 in Lean: plan recorded, NOT carried out; a decision 2026-12-05.)
     Target: occ_N(v) <<_v N (log log N)^{v-1}/log N for fixed v >= 4. This is one loglog weaker than the refereed
     D-eff2, because the machine-checked first occurrence is k^{C (log log k)^2}. Estimated at about 800 lines.
     (a) n_z from QP.first_occurrence_quasipoly, with z = exp(c log N/(log log N)^2). Cheap.
     (b) DensityAll.occ_le_few (notes/07), used as is: occ_N(v) <= n_z + 3 + z + #fewSet N z (v-3). Cheap.
     (c) Upper-bound sieve Phi(X, z) << X/log z. This is BrunSieve's Bonferroni with r even (about 150 lines,
         reusing BrunSieve), plus prod_{p<=z}(1-1/p) <= 1/log z via sum_{n<=z} 1/n <= prod (1-1/p)^{-1}
         (about 80 lines).
     (d) Split x = s·r with s z-smooth with <= v-3 primes and r z-rough. Use
         sum_s 1/s <= C (sum_p 1/(p-1))^{v-3} with ChebyshevSum.recip_sum_le (constant 4·harmonic, so 4^{v-3}).
         About 250 lines.
     (e) z-smooth x <= N with <= v-3 distinct primes: at most N^{o(1)}. About 100 lines.
     (f) Assembly and asymptotics. About 200 lines.
     Nothing is missing from the tools; only the length.
     UPDATE (same day): DONE after all, at a request. NT/BrunUpper.lean (`brun_upper`, `smooth_recip_le`, `V_le`)
     and DensityRate.lean (`Rate.occ_rate`), about 1,010 lines. For v >= 4 and log2 log2 N >= 40·2^33 + v + 2:
         occ_N(v) <= (4·10^6 e 17^{v-3}/log 2 + 1) · N (log2 log2 N + 1)^{v-1} / log2 N.
     Standard axioms; no cited theorem.

