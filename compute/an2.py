"""an2.py -- vectorised measurements on a stored fc run.  Usage: python3 an2.py F.bin outdir
Outputs (TSV): primes_by_decade.tsv, gap3_stats.tsv, mult_ratio.tsv, prime_mult_dist.tsv,
small_value_sources.tsv, cascade.tsv, newprime_size.tsv, alpha_fit.tsv
"""
import sys, numpy as np

F = np.fromfile(sys.argv[1], dtype=np.uint32)
out = sys.argv[2]
N = len(F) - 1
V = int(F.max()) + 2

def sieve(M):
    s = np.ones(M + 1, dtype=bool); s[:2] = False
    for i in range(2, int(M ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return s

isP = sieve(V)
pF = isP[F]
# first-occurrence flags
_, first_idx = np.unique(F, return_index=True)
isFirst = np.zeros(N + 1, dtype=bool); isFirst[first_idx] = True
newP = pF & isFirst

def w(name, header, rows):
    with open(f"{out}/{name}", "w") as f:
        f.write("\t".join(header) + "\n")
        for r in rows: f.write("\t".join(str(x) for x in r) + "\n")

# 1. primes by decade: fraction of terms that are prime, fraction new; compare 1/log(mean)
rows = []
lo = 10
while lo <= N:
    hi = min(10 * lo, N + 1)
    seg = F[lo:hi].astype(np.float64)
    m = seg.mean()
    fp = pF[lo:hi].mean(); nnew = int(newP[lo:hi].sum())
    # expected prime fraction if terms were random integers distributed like seg: mean of 1/log(x)
    exp_fp = np.mean(1.0 / np.log(np.maximum(seg, 3)))
    rows.append((lo, hi, f"{m:.1f}", f"{fp:.4f}", f"{exp_fp:.4f}", int(pF[lo:hi].sum()), nnew, f"{nnew / (hi - lo):.3e}",
                 f"{nnew / max(1, pF[lo:hi].sum()):.4f}"))
    lo *= 10
w("primes_by_decade.tsv", ["lo", "hi", "mean_F", "frac_prime_terms", "mean_1/logF", "prime_terms", "new_primes", "new_primes_per_step", "new/prime_terms"], rows)

# 2. gaps between consecutive 3s in late windows
pos3 = np.flatnonzero(F == 3)
rows = []
for a in [10 ** 6, 10 ** 7, 10 ** 8, 5 * 10 ** 8]:
    b = 2 * a
    if b > N: continue
    p = pos3[(pos3 >= a) & (pos3 < b)]
    g = np.diff(p).astype(np.float64)
    mu = g.mean()
    q = np.quantile(g, [0.5, 0.9, 0.99, 0.999])
    # exponential reference: median = mu ln2, q90 = mu ln10, q99 = mu ln100
    rows.append((a, b, len(p), f"{mu:.1f}", f"{g.std() / mu:.3f}", f"{q[0] / mu:.3f}", f"{q[1] / mu:.3f}", f"{q[2] / mu:.3f}", f"{q[3] / mu:.3f}",
                 f"{g.max() / mu:.2f}", f"{np.log(len(g)):.2f}", f"{(g <= 3).mean():.4f}"))
w("gap3_stats.tsv", ["lo", "hi", "num3", "mean_gap", "CV", "median/mean(exp:0.693)", "q90/mean(exp:2.303)", "q99/mean(exp:4.605)",
                     "q999/mean(exp:6.908)", "max/mean", "log(#gaps)", "frac_gap<=3"], rows)

# 3. multiplicity ratio m_N(v)/m_N(3) at N = 10^5..10^9, and fit of m_N(v) ~ v^-beta
rows = []
Ns = [10 ** k for k in range(5, 10) if 10 ** k <= N]
counts = {n: np.bincount(F[:n + 1], minlength=V) for n in Ns}
for v in [3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 20, 30, 50, 100, 200, 500, 1000, 2000, 5000, 10000]:
    rows.append([v] + [f"{counts[n][v] / counts[n][3]:.4f}" for n in Ns])
w("mult_ratio.tsv", ["v"] + [f"m(v)/m(3)@{n}" for n in Ns], rows)
rows = []
for n in Ns:
    c = counts[n]; m3 = c[3]
    # exponent beta in m(v) ~ v^-beta fitted on v in [10, 1000]
    vs = np.arange(10, 1001); y = c[vs].astype(float)
    beta = -np.polyfit(np.log(vs), np.log(np.maximum(y, 1)), 1)[0]
    # largest v such that every u <= v has m(u) >= 1 (first missing - 1); value v* where m(v) falls to 1/2 of m(3)
    half = int(np.argmax((c[3:] < m3 / 2))) + 3
    tenth = int(np.argmax((c[3:] < m3 / 10))) + 3
    rows.append((n, m3, f"{beta:.3f}", half, tenth, f"{F[:n + 1].mean():.1f}"))
w("mult_shape.tsv", ["N", "m(3)", "beta_fit_v10..1000", "first_v_with_m<m3/2", "first_v_with_m<m3/10", "mean_F"], rows)

# 4. distribution of multiplicities of primes at N, vs differences m(j)-m(j+1)
c = counts[Ns[-1]]
primes = np.flatnonzero(isP[:V] & (c[:V] > 0))
pm = c[primes]
rows = []
for k in [1, 2, 3, 4, 5, 10, 20, 50, 100, 1000, 10000, 100000]:
    rows.append((k, int((pm >= k).sum()), int(c[k + 2]), f"{(pm >= k).sum() / c[k + 2]:.4f}"))
w("prime_mult_dist.tsv", ["k", "#primes_q_with_m(q)>=k", "m(k+2)", "ratio"], rows)

# 5. sources of small values: for successor j, is the predecessor prime, 4, or composite?
prev = F[:-1]; nxt = F[1:]
rows = []
for j in [3, 4, 5, 6, 7, 8, 10, 12, 20, 50, 100]:
    sel = nxt == j
    pr = prev[sel]
    pp = isP[pr]
    rows.append((j, int(sel.sum()), f"{pp.mean():.4f}", f"{(pr == 4).mean():.4f}", f"{(~pp & (pr != 4)).mean():.4f}"))
w("small_value_sources.tsv", ["j", "m(j)", "frac_pred_prime", "frac_pred_4", "frac_pred_other_composite"], rows)

# 6. cascade after a new prime: positions t of new primes (t>=1000); look at F(t..t+6)
tp = np.flatnonzero(newP)
tp = tp[(tp > 1000) & (tp < N - 10)]
K = 8
M = np.stack([F[tp + i] for i in range(K)], axis=1).astype(np.int64)
k3 = np.cumsum(F == 3)[tp + 1]  # index of the 3 that follows
rows = []
rows.append(("all", len(tp), f"{(M[:, 1] == 3).mean():.4f}", f"{(M[:, 2] == k3 + 2).mean():.4f}",
             f"{np.median(M[:, 3] / M[:, 2]):.2f}", f"{np.median(M[:, 4] / np.maximum(M[:, 3], 1)):.2f}",
             f"{(np.min(M[:, 2:], axis=1) < 100).mean():.4f}"))
w("cascade.tsv", ["set", "n_events", "frac_next_is_3", "frac_2nd_is_k3+2", "median_F3/F2", "median_F4/F3", "frac_small(<100)_in_next6"], rows)
with open(f"{out}/cascade_examples.tsv", "w") as f:
    f.write("t\tF(t)=p\tF(t+1..t+7)\n")
    for i in np.linspace(0, len(tp) - 1, 25).astype(int):
        f.write(f"{tp[i]}\t" + "\t".join(str(x) for x in M[i]) + "\n")

# 7. size of new primes relative to running mean and running max
rows = []
cm = np.maximum.accumulate(F)
for a in [10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8, 5 * 10 ** 8]:
    if 2 * a > N: continue
    t = np.flatnonzero(newP[a:2 * a]) + a
    p = F[t].astype(float)
    meanw = F[a:2 * a].mean()
    pred = F[t - 1]
    rows.append((a, len(t), f"{np.median(p) / meanw:.3f}", f"{np.quantile(p, 0.1) / meanw:.3f}", f"{np.quantile(p, 0.9) / meanw:.3f}",
                 f"{np.median(p / cm[t]):.4f}", f"{np.median(pred) / meanw:.3f}", f"{isP[pred].mean():.4f}"))
w("newprime_size.tsv", ["window_lo", "#new_primes_in_[lo,2lo)", "median(p)/mean_F", "q10(p)/mean_F", "q90(p)/mean_F", "median(p/running_max)",
                        "median(pred)/mean_F", "frac_pred_prime"], rows)

# 8. growth exponents: local slopes of mean_F, max, m(3), first-missing between N and 10N
cs = np.cumsum(F, dtype=np.float64)
rows = []
for k in range(4, 10):
    a, b = 10 ** (k - 1), 10 ** k
    if b > N: break
    ma, mb = cs[a] / (a + 1), cs[b] / (b + 1)
    n3a, n3b = (F[:a + 1] == 3).sum(), (F[:b + 1] == 3).sum()
    rows.append((b, f"{np.log10(mb / ma):.3f}", f"{np.log10(cm[b] / cm[a]):.3f}", f"{np.log10(n3b / n3a):.3f}",
                 f"{b / mb:.1f}", f"{np.log(b / mb) / np.log(np.log(b)):.3f}"))
w("alpha_fit.tsv", ["N", "slope_mean(N/10..N)", "slope_max", "slope_count3", "N/mean", "log(N/mean)/loglogN"], rows)
print("done")
