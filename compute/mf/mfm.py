"""mfm.py -- history-aware ("marching") mean field for the factor-counting sequence (notes/02_data.md §16).
Time variable a = ln M (M = m(3) = number of primes seen); heights x = y/M; R = dN/dM.
  MF1  landing law per step lambda_i(x) from the small-value profile c_i:
         current term small j (prob sigma_j = c(j)/r)       -> lands at kappa(j) = sum_{d|j, d>=3} c(d)
         current term bulk composite (random integer Y)     -> lands at K(Y) = sum_{d|Y, 3<=d<=D} c(d)
         current term bulk prime (prob 1/ln(xM))            -> lands on a small value
  MF2  landings per integer now at height x, from the whole history:
         H_i(x) = H_pre(x e^{a_i-a_0}) + sum_{l<i} R_l lambda_l(x e^{a_i-a_l}) da ;  s_i = 1 - exp(-H_i)
  MF5  R_i = 1 / int lambda_i (1 - s_i)/ln(xM) dx   (instantaneous rate of landing on unseen primes)
       N_{i+1} = N_i + R_i (M_{i+1} - M_i)
  MF3  primes: pre-history primes (weight M_0/M) with stationary pre-history revisits, and primes discovered in step l
       (weight dM_l/M) at heights x0 ~ lambda(1-s)/ln; revisits ~ Poisson(sum_l R_l lambda_l(height at l) da);
       G_i(k) = P(1 + revisits >= k)
  MF4  c_{i+1}(j) = G_i(j-2) (1 + eps(j)), eps = measured 2q-family correction (at 1e9; input)
The pre-history before a_0 is the stationary solution with lambda_0 frozen.
Usage: python3 mfm.py occ_N0.bin N0 occ_1e9.bin [da] [Mend] [out.tsv]
"""
import sys, numpy as np
o0 = np.fromfile(sys.argv[1], dtype=np.uint32).astype(float); N0 = float(sys.argv[2])
o9 = np.fromfile(sys.argv[3], dtype=np.uint32).astype(float)
da = float(sys.argv[4]) if len(sys.argv) > 4 else 0.1
Mend = float(sys.argv[5]) if len(sys.argv) > 5 else 5e6
outname = sys.argv[6] if len(sys.argv) > 6 else "mfm_trajectory.tsv"
D = 3000; rng = np.random.default_rng(2)
V9 = len(o9) - 1
isP = np.ones(V9 + 1, bool); isP[:2] = False
for i in range(2, int(V9 ** 0.5) + 1):
    if isP[i]: isP[i * i::i] = False
M9 = o9[3]; c9 = o9[:D + 1] / M9
p9 = o9[isP]; p9 = p9[p9 > 0]
G9 = np.array([(p9 >= k).sum() for k in range(D + 1)], float) / M9
eps = np.zeros(D + 1)
for j in range(4, D + 1):
    if G9[j - 2] > 0: eps[j] = c9[j] / G9[j - 2] - 1
M0 = o0[3]
c = np.zeros(D + 1); n0 = min(D, len(o0) - 1); c[:n0 + 1] = o0[:n0 + 1] / M0; c[3] = 1
L = 200000; Y0 = 10 ** 9
sm = np.ones(L, bool)
for p in np.flatnonzero(isP[:int((Y0 + L) ** 0.5) + 1]): sm[(-Y0) % p::p] = False
comp = ~sm
masks = [None] * (D + 1)
for d in range(3, D + 1):
    m = np.zeros(L, bool); m[(-Y0) % d::d] = True; masks[d] = m[comp]
Lc = comp.sum()
dx = 0.02; X = np.arange(0, 200, dx); NX = len(X)

def landing(c, r, M):
    K = np.zeros(Lc)
    for d in range(3, D + 1):
        if c[d] > 1e-9: K[masks[d]] += c[d]
    hK, _ = np.histogram(K, bins=NX, range=(0, NX * dx)); lawK = hK / hK.sum()
    kap = np.zeros(D + 1)
    for d in range(3, D + 1): kap[d::d] += c[d]
    sig = c[3:] / r; st = min(sig.sum(), 0.9); sig = sig * (st / max(sig.sum(), 1e-12))
    lam = np.zeros(NX); np.add.at(lam, np.minimum((kap[3:] / dx).astype(int), NX - 1), sig)
    bulk = lawK.copy(); pr = 1.0 / np.log(np.maximum(X * M, 3.0))
    for _ in range(5):
        ln = lam.copy() + (1 - st) * (bulk * (1 - pr)).sum() * lawK
        ln[0] += (1 - st) * (bulk * pr).sum()
        bulk = ln / ln.sum()
    return ln / dx, st

def cumPhi(lam):
    return np.concatenate([np.cumsum((lam / np.maximum(X, dx / 2) * dx)[::-1])[::-1][1:], [0]])

hist = []
a = np.log(M0); a0 = a; M = M0; N = N0; r = N0 / M0
out = open(outname, "w")
out.write("M\tN_model\tN/M\tR=dN/dM\tXf/M\tmax/M\tc4\tc5\tc6\tc20\tc100\tG2\tsmall_share\n")
disc = []
Hpre = Phi0 = xpre_pool = None; R0 = None
while M < Mend:
    lam, st = landing(c, r, M)
    lnM = np.log(np.maximum(X * M, 3.0))
    if Hpre is None:
        Phi0 = cumPhi(lam)
        lo, hi = 1.0, 1e7
        for _ in range(80):
            mid = (lo * hi) ** 0.5
            rt = (lam * np.exp(-mid * Phi0) / lnM * dx)[X > 0.5].sum()
            if 1.0 / mid > rt: lo = mid
            else: hi = mid
        R0 = (lo * hi) ** 0.5; Hpre = R0 * Phi0
        pp = lam * np.exp(-Hpre) / lnM; pp[X < 0.5] = 0; pp /= pp.sum()
        xpre_pool = X[rng.choice(NX, size=200000, p=pp)] + dx * rng.random(200000)
    Hh = np.interp(X * np.exp(a - a0), X, Hpre, right=0.0)
    for (al, Rl, laml) in hist:
        Hh += Rl * np.interp(X * np.exp(a - al), X, laml, right=0.0) * da
    rate = (lam * np.exp(-Hh) / lnM * dx)[X > 0.5].sum()
    R = 1.0 / rate
    H = Hh + R * lam * da; s = 1 - np.exp(-H)
    hist.append((a, R, lam))
    unseen = np.cumsum((1 - s) * M * dx); xf = X[np.argmax(unseen >= 1)]
    tail = np.cumsum((lam * dx)[::-1])[::-1]; xmax = X[np.argmax(tail * R * M < 1)]
    p0 = lam * np.exp(-Hh) / lnM; p0[X < 0.5] = 0; p0 /= p0.sum()
    disc.append((len(hist) - 1, X[rng.choice(NX, size=3000, p=p0)] + dx * rng.random(3000)))
    wpre = M0 / M
    nsamp = 60000; cnts = []
    k = max(1, int(round(wpre * nsamp)))
    x0 = rng.choice(xpre_pool, k); age = rng.exponential(1.0, k); xa = x0 * np.exp(-age)
    Lam = R0 * (np.interp(xa, X, Phi0) - np.interp(x0, X, Phi0))
    for (al, Rl, laml) in hist:
        Lam += Rl * np.interp(xa * np.exp(-(al - a0)), X, laml) * da
    cnts.append(1 + rng.poisson(np.minimum(Lam, 1e8)))
    for (l0, x0s) in disc:
        w = np.exp(hist[l0][0]) * (np.exp(da) - 1) / M
        k = max(1, int(round(w * nsamp)))
        xs = rng.choice(x0s, k); Lam = np.zeros(k)
        for l in range(l0, len(hist)):
            al, Rl, laml = hist[l]
            Lam += Rl * np.interp(xs * np.exp(-(al - hist[l0][0])), X, laml) * da
        cnts.append(1 + rng.poisson(np.minimum(Lam, 1e8)))
    cnts = np.concatenate(cnts)
    G = np.array([(cnts >= kk).mean() for kk in range(D + 1)])
    c_new = np.zeros(D + 1); c_new[3] = 1
    for j in range(4, D + 1): c_new[j] = G[j - 2] * (1 + eps[j])
    line = f"{M:.0f}\t{N:.4g}\t{N / M:.1f}\t{R:.1f}\t{xf:.2f}\t{xmax:.2f}\t{c[4]:.4f}\t{c[5]:.4f}\t{c[6]:.4f}\t{c[20]:.4f}\t{c[100]:.4f}\t{G[2]:.4f}\t{st:.4f}"
    out.write(line + "\n"); out.flush(); print(line, flush=True)
    c = 0.5 * c + 0.5 * c_new
    Mn = M * np.exp(da); N += R * (Mn - M); M = Mn; a += da; r = N / M
