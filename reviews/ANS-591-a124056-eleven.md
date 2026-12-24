> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the first version of `notes/13_eleven.md`, which is not published. The line numbers are those of that version. The two changes asked for here (the family of values up to L in §1 of the report, and the omitted words in Lemma Z in its §2) were then made in the note, and `ANS-598-a124056-eleven-confirm.md` is the report on the repaired text. The method comes from a pull request (lefttosolve2/open-math-agents#281431, by @Valdemar1703) that names the same family of models for its own proof, so the referee may not be independent of the source of the method. References to internal files are replaced by short descriptions; the mathematics and the verdicts are unchanged. "The supplied checker" is `compute/check_a124056_eleven.py`. The referee's program `independent_audit.py` is not included.

# Referee report on Note 13: “11 occurs infinitely often in A124056”

**Verdict: one repairable GAP in the finite-family setup. With the explicit repair below, Theorem 7 is PROVED as a hand proof.**

The six-case classification, the pair bounds, the exclusions of consecutive runs, and the chronology of the auxiliary pairs are correct. In particular, the chronological gap identified in the earlier review of note 12 does not recur.

All references to lines below are to the supplied `13_eleven.md`, unless another note is named. I accept the previously established results specified in the request; I checked the transfers needed here directly. No infinitude result for 8, 9 or 10 is needed.

| Requested item | Verdict |
|---|---|
| §1: Lemma Z without assuming 10 finite | **PROVED** |
| §2: pair bound 86 and output cutoff 300 | **PROVED** |
| §2: transfer of Lemmas P, N and K | **GAP** concerning untracked emitters; repaired below |
| §3: six sets and their sums | **PROVED** with the setup repair |
| §4.1: Lemma B and the interval \([39,177]\) | **PROVED** |
| §4.2: case \(A_5\) | **PROVED** with the setup repair |
| §4.3: case \(B_1\), including chronology | **PROVED** with the setup repair |
| §6: parameter order and simultaneous choices | **PROVED** with the setup repair |

## 1. The finite-family gap and its repair

Line 24 specifies:

> “the family of values is \(3\le v\le300\)”

But line 15 asserts:

> “every emitter that is not in \(D(s)\) is slow at \(s\).”

With the stated definitions, fast and slow are defined only for values in the selected finite family. The argument has not established that every emitter is at most 300. Consequently, an emitter greater than 300 is neither defined to be slow nor covered by the estimate (1).

This matters in lines 96 and 102. The set \(F\) contains **all** other emitters, and the proof uses

> “There are three slow emitters, so by Lemma K, \(C_n(p_1)\le5\).”

An untracked emitter cannot simply be counted as slow. The same precision is needed in the all-emitter formulation of Lemma K at line 32.

**Repair.** Under the assumption that 11 is finite, let \(\mathcal E\) be the set of emitters. The preliminary argument already proves \(|\mathcal E|\le8\). Set
\[
L=\max\bigl(\{300\}\cup\mathcal E\bigr).
\]
In line 24, use the finite family
\[
3\le v\le L
\]
for the Helly extraction, the definitions of fast and slow, \(D(t)\), good points, and the slow-value gaps in (1). In the density construction imported from note 12, define \(c(t)\) using this enlarged family as well.

The bounds on **outputs** remain 300.

This repair is noncircular:

- There are finitely many emitters before the limit-function construction.
- Lemma 2′ applies to every fixed value, so it applies throughout this finite family.
- Lemma 7 applies to the enlarged family with the same proof.
- Its prime case gives \(r(t)\le8\).
- The classification in §3 already allows elements greater than 26 and excludes them. Thus enlarging the family creates no additional surviving case.

Now every emitter has a limit function, and a fast emitter necessarily belongs to \(D(s)\): its proper divisors at least 3 are finite. Hence every emitter outside \(D(s)\) is indeed slow.

**Status:** the literal supplied setup has a **GAP**, fully repaired by this finite enlargement. All subsequent verdicts use this repair.

## 2. Section 1: Lemma Z — PROVED

The proof of Lemma Z in note 12 does not need 10 to be finite.

There is an extraneous sentence in note 12, line 21:

> “and no output is 10”

That sentence is unavailable under the present hypothesis and should be omitted when transferring the proof. It is not used by the actual combinatorial implication.

In Step 3, “10 is excluded” means that 10 belongs to
\[
\mathcal V=\{v\in[5,30]:3\nmid v,\ 4\nmid v\},
\]
while the temporary assumption is that every output is a multiple of 3 or 4. It does **not** mean that 10 is finite.

Here is the finite argument independently reconstructed. Suppose all
\[
y_j=2+s+j+c_j
\]
are multiples of 3 or 4, where the \(c_j\) are nondecreasing, belong to \(\{0,1,2\}\), end in 2, and have at least two positive entries.

| \(s\) | Possible avoiding prefix and obstruction |
|---|---|
| 4 | \(c_1=1\) forces \(c_2=1\), followed by output 10 or 11. If \(c_1=2\), the next output is 10. |
| 5 | The only potentially completed prefix is \((0,0,2)\), producing \(8,9,12\); it has only one positive entry. Extending it produces 13. |
| 6 | The prefix \((0,2)\) produces \(9,12\), but has only one positive entry. Extending it produces 13. |
| 7 | The first output forces \(c_1=2\), producing 12; the next output is 13. |
| 8 | The first output forces \(c_1=1\), producing 12; the next output is 13 or 14. |

Every obstruction belongs to \(\mathcal V\).

The other steps also transfer:

- Every proper divisor at least 3 of a member of \(\mathcal V\) is again in \(\mathcal V\). Thus the inversion induction in Step 1 is valid.
- Both deliveries of \(p_0q\) occur after the corresponding delivery of \(q\). At their visits, \(c_j\ge1\), and at the later delivery \(c_k=2\).
- The inversion lemma and the required fixed-value bounds are general statements, not statements restricted to values at most 10.
- Lemma 3 of note 09 supplies \(M\ge U^{1-o(1)}\) without assuming 10 finite.

Therefore
\[
Z_N\ge U_N^{1-o(1)},
\qquad
\varphi_3(x)=\varphi_4(x)=\varphi_5(x)=x.
\]

## 3. Section 2: preliminary bounds and transferred lemmas

### Pair bound and cutoff — PROVED

The thirty numbers listed in line 26 are exactly the integers in \([3,89]\) divisible by none of \(3,4,5,7\).

Besides these four emitters, there are at most four others. By (E1), each additional emitter covers at most two members of that list. Hence at least
\[
30-4\cdot2=22
\]
members are finite.

For a sufficiently large pair,
\[
y_j=2+j+\sigma_j,\qquad \sigma_j\le16.
\]
There are \(y_j-2\) integers in \([3,y_j]\), and precisely \(j\) are outputs among the first \(j\) visits. Therefore exactly \(\sigma_j\le16\) are missing.

If \(y_j\ge89\), all 22 finite values would be missing, a contradiction. Thus
\[
y_j\le88,\qquad C(pq)\le86.
\]

The first output of a triple is consequently at most
\[
3+3\cdot8+3\cdot86=285.
\]
Since \(r\le8\), the required consecutive run ends at most at
\[
285+7=292<300.
\]

The use of \(r\le8\) here is not circular: the prime case of Lemma 7 gives that bound without using the triple-output estimate.

### Lemma 7 — PROVED

The proof transfers:

- Part (a) needs a fixed bound for first outputs; the bounds above provide it.
- Part (b) uses (1) and the exceptional-output bound for proper divisors.
- Part (c) needs a lifetime visit bound for proper prime or pair divisors. The bounds 8 and 86 are both below 100.
- Part (d) uses source counting for the finitely many tracked slow values.

The enlargement to \(L\) changes only a finite number of estimates. All outputs used in the final contradictions remain below 300.

### Lemmas P, N and K — PROVED after the setup repair

**Lemma P.** At a grid point \(z\in[s-\rho,s-3\rho/4]\), before \(J\), an emitter in \(D(s)\) has count at least
\[
T^{s-2\rho-o(1)}.
\]
Its eventual consecutive outputs therefore include every large integer at most \(T^{s-3\rho}\).

**Lemma N(i).** A near object has fixed size exponent strictly below \(s\). For sufficiently small \(\rho\), the count of each \(v\in D(s)\) before \(J\) exceeds that object by a power of \(T\). The exceptional-output set has size at most \(T^{s-c+o(1)}\), so the atom bound makes its probability \(o(1)\).

**Lemma N(ii).** For each tracked slow value, source counting and the atom bound give
\[
T^{s-c+o(1)}
   \cdot O\!\left(T^{-s+c/2+\rho}\right)
 =T^{-c/2+\rho+o(1)}=o(1)
\]
when \(\rho<c/4\). This covers all relevant visits up to time \(s+\rho\), including visits of pairs. A fifth visit of a near prime outputs 7, so if 7 is slow, that prime has at most four such visits.

**Lemma K.** A slow emitter has not delivered a near prime by time \(s+\rho\), because its largest output is at most its count plus a fixed constant. It delivers that prime later. These later deliveries are distinct, so the lifetime cap gives
\[
r(s)+\#\{\text{slow emitters}\}\le8
\]
and the stated upper bound for near-prime counts.

## 4. Section 3: Proposition \(1'\) — PROVED

Facts (E1)–(E4) are valid with the setup repair.

For (E4), if \(d\in D(s)\) were not an emitter, an infinite proper divisor of \(d\) would contain an emitter \(e<d\). Since \(d\) has no fast proper divisor, \(e\) would be slow. Thus absence of slow emitters forces every member of \(D(s)\) to be an emitter.

The pair construction gives
\[
C(p)\ge k,\quad C(q)\ge r,\quad
C(p)\le8,\quad C(q)\le h,
\]
and a covered run starting at \(y=3+\sigma\). Its endpoint is at most 26.

The case analysis in lines 53–61 is exhaustive:

| Case | Surviving possibility |
|---|---|
| \(r=3\) | None |
| \(r=4,\ 7\notin D\) | \(D=B_1,\ y=15,\ \sigma=12\) |
| \(r=4,\ 7\in D\) | None |
| \(r=5\) | \(D=A_5,\ y=14,\ \sigma=11\) |
| \(r=6\) | \(D=A_6,\ y\in\{15,16\},\ \sigma\in\{12,13\}\) |
| \(r=7\) | \(D=G_7,\ y\in\{18,19\},\ \sigma\in\{15,16\}\) |
| \(r=8\) | \(D\in\{G_8,G_8'\},\ y=19,\ \sigma=16\) |

The restrictions involving \(k\) are essential and correctly used:

- At \(r=5\), the candidate \(g=13,y=12\) makes \(k=5\), contradicting \(y\ge3+k+r=13\).
- At \(r=6\), the required prime elements make \(k=6\), leaving only starts 15 and 16.
- At \(r=7\), the candidates involving 17 at starts 14, 15 or 16 violate the corresponding improved lower bound for \(y\).
- At \(r=8\), Lemma K excludes slow emitters. By (E4), \(k=8\), so both prime counts equal 8 and \(\sigma=16\). Covering \(19,\ldots,26\) then requires \(19,22,23\) and either 13 or 26.

In case \(B_1\), the near prime has exactly four visits, and \(\sigma=12\) forces the small prime to have eight.

The classification applies to every pair satisfying the successful lemma events. Thus the claimed failure probability \(O(\kappa)+o(1)\) follows, rather than merely an existence statement.

## 5. Section 4.1: Lemma B and the large cases — PROVED

All members of \(A_6,G_7,G_8,G_8'\) are emitters. Thus the numbers of additional emitters are at most \(2,1,0,0\), respectively.

For any such additional emitter \(f\), (E1) says that, up to 142, only \(f\) and \(2f\) can be uncovered by \(3,4,5,7\). Therefore \(f\) covers at most two numbers not already covered by \(D(s)\).

Suppose there are 51 visits and put \(t=\sigma_1\in[6,16]\). Exactly
\[
\sigma_{51}-t\le16-t
\]
integers between the first and last outputs are omitted. Consequently
\[
\#\{v\in[3+t,53+t]:D(s)\text{ does not cover }v\}
 \le16-t+2|F|.
\]

The four lists in lines 75–78 are correct. Their counts on \([19,59]\), and the separate treatment of \(t=6,7\), contradict this inequality in every case. Hence every such pair has at most 50 visits.

The lower bound \(\sigma\ge6\) in line 84 is justified. Lemma 7(a), applied at a pair’s own size, puts its first visit after its factors have each received their deliveries from the everywhere-fast values \(3,4,5\).

Lemma P then gives
\[
39\le y\le177.
\]

The displayed set \(U\) has 47 elements. None is divisible by any member of the four candidate sets. Its consecutive gaps are at most 6, its first element is 37, and its last is 181. These endpoint facts ensure that every
\[
[y,y+5],\qquad 39\le y\le177,
\]
contains an element of \(U\). The required run is impossible.

The supplementary “next run” statements are also correct: after 177, the first starts are 182 for \(A_6\), and 242 for each of the other three sets.

## 6. Section 4.2: case \(A_5\) — PROVED after the setup repair

The density construction imported from note 12 validly chooses \(b_2,\beta,b_3\) with
\[
b_3<c(\beta)/2
\]
and all required centers good. Requiring \(s-b_2\) and \(s-b_3\) to be good adds only null-set exclusions.

The auxiliary intervals are later than the triple interval. Therefore their upper bounds on prime counts transfer backwards to the triple’s starting time \(n\), yielding
\[
C_n(p_i)\in\{5,6\}.
\]

Applying **full Lemma 7 at each near pair’s own size**, as line 99 now does, gives its first three consecutive outputs. Their sum satisfies
\[
6\le\sigma'\le12.
\]
The only covered three-term runs starting in \([9,15]\) begin at 14 and 15, giving \(\sigma'\in\{11,12\}\).

If \(\sigma'=12\), the pair stops after at most four visits, contrary to Lemma P. If \(\sigma'=11\), there is at most one later omission, and at most seven visits are possible:
\[
14,15,16,17,18,20,21.
\]
Thus each near pair has between five and seven visits.

For the small pair, Proposition \(1'\) at \(\beta\), together with the earlier placement of its interval, leaves the stated starts
\[
(\sigma_\beta,r(\beta))\in\{(12,4),(11,5),(12,6)\}.
\]
Its outputs start at 14 with at most one omission, or at 15 with none.

The bounds 12 and 14 in line 100 are valid:

- Thirteen visits require outputs containing at least three of \(19,22,23,26\).
- Fifteen visits require outputs containing at least four of \(19,22,23,26,29\).
- Each additional emitter covers at most one member of the applicable list.

For \(|F|\le2\),
\[
33\le y\le47.
\]

For \(|F|=3\), the repaired setup makes all three additional emitters slow. Lemma K gives \(C_n(p_1)=5\). The near-pair initial sums are consequently 11, both other prime counts are 6, and both near pairs have exactly five visits. Hence
\[
y=30+C_n(p_2p_3)\in[35,44].
\]

Every five-term interval starting in \([33,47]\) meets
\[
37,38,41,43,46,47,
\]
which are uncovered by \(A_5\). The admissible starts 14, 32 and 48 stated in the text are correct; none lies in the required range.

Thus \(D(s)\ne A_5\) at every good point.

## 7. Section 4.3: case \(B_1\), chronology and choices — PROVED

The reversed signs in line 108 give the required reversed chronology.

For the triple,
\[
S_P>s+\rho/4.
\]
For either auxiliary pair,
\[
S_{\mathrm{aux}}<s+\rho/24.
\]
Their exponent separation exceeds \(5\rho/24\).

An interval \(J\) lies between exponent times \(S-2\eta\) and \(S+2\eta\), with \(\eta=4\kappa\rho\). Thus every auxiliary interval ends before the triple interval begins whenever
\[
16\kappa<5/24.
\]

The imposed subwindows have positive probability bounded below independently of sufficiently small \(\rho\). The conditions are compatible with all the lemma applications.

At an auxiliary interval’s start, Proposition \(1'\) gives eight visits of its small prime \(p_i\). Since this interval precedes \(n\), and large primes have at most eight visits in total,
\[
C_n(p_2)=C_n(p_3)=8.
\]
Lemma N gives \(C_n(p_1)=4\).

The near pairs’ own intervals precede the triple interval because their centers lie a fixed positive distance below \(s\), whereas \(\rho\) is chosen afterwards. Their first three outputs force \(\sigma'=12\); monotonicity and the upper bound 12 then make this sum constant up to \(n\). Each near pair has exactly four visits.

The invocation \(D(\beta)\ne A_5\) is legitimate. Section 4.2 excluded that case at **every good point**, and \(\beta\) was chosen good. There is no circular dependence on §4.3.

For the small pair, suppose there are 23 visits. Its initial sum belongs to
\[
\{12,13,15,16\},
\]
and it omits at most \(16-\sigma_1\le4\) integers between its first and last outputs.

The interval contains
\[
19,22,23,26,29,31,37.
\]
These seven values are uncovered by \(3,4,5,7,17\). Each additional emitter covers at most one, forcing at least four omissions. Therefore \(\sigma_1=12\), all four possible omissions are used, and the full output interval is \([15,41]\).

That larger interval has nine uncovered values:
\[
19,22,23,26,29,31,37,38,41.
\]
Only the emitter 19 can cover two, namely 19 and 38. Three additional emitters therefore cover at most four, requiring at least five omissions—a contradiction.

Thus the small pair has at most 22 visits, and
\[
35\le y=31+C_n(p_2p_3)\le53.
\]
Every required four-term interval meets the uncovered list in line 119. This completes the contradiction.

The complete choice order is valid:

1. Fix the repaired finite family, its limit functions, and the good point \(s\).
2. Choose all exponent centers, including \(\beta\), using the density argument.
3. Choose \(\kappa\) small enough for chronology and the finite union bound.
4. Choose \(\rho\) small enough for all good-point estimates, window separations and fixed-center separations.
5. Take \(T\) sufficiently large along the selected subsequence.

The positive-probability ordering event is imposed before selecting a realization. No prime-count bound is transferred in the wrong temporal direction.

## 8. Numerical verification and final status

**Numerical:** the supplied checker exited successfully, and its output matched the supplied output byte for byte.

I also wrote and ran `independent_audit.py`. It is a separate implementation, although I had read the supplied checker; this was not a blind computational audit. It verified:

- No avoiding Lemma Z history for \(s=4,\ldots,8\), over nondecreasing histories of lengths 2 through 12.
- Exactly the six classified sets and their stated sums, allowing additional elements above 26.
- The 51-visit contradiction for every \(t=6,\ldots,16\) in Lemma B.
- The set \(U\), maximum gap 6, and every required triple-run exclusion.
- Pair-history maxima \(40,39,39,34\), with additional emitter candidates through 300.
- Small-pair maxima 11 and 14 in case \(A_5\), and 22 in case \(B_1\), with candidates through 300.
- The stated lists of admissible starts.
- The first 200,000 sequence terms directly from the recurrence: 644 occurrences of 11, and 1,372 checked visits of products of two distinct primes at least 37, with no formula mismatch.

These computations support the finite checks; the arguments above supply the hand proof.

**Final mathematical status:** the supplied text needs the explicit finite-family repair in §1 of this report. After that repair, every requested step is justified, and
\[
\boxed{\text{11 occurs infinitely often in A124056.}}
\]
