"""mf.py -- mean-field fixed point for the factor-counting sequence (notes/04 §18.5; notes/02_data.md §16).

Scaled variables: heights x = y/M (M = m(3) = number of primes seen); R = dN/dM (steps per new prime); a = ln M (age).
Unknown: the small-value profile c(d) = occ(d)/M (d = 3..D).

MF1 landing law per step:  lambda(x) = sum_j sigma_j delta(x - kappa(j))                 (current term = small value j)
                                     + w_bulk * (1 - E[1/ln(xM)]) * Law(K(Y))           (current term = bulk composite)
        sigma_j = c(j)/r (r = N/M = beta*R), kappa(j) = sum_{d|j, d>=3} c(d), K(Y) = sum_{d|Y, 3<=d<=D} c(d), Y a random integer.
        Bulk prime terms produce small values (mass at x ~ 0).
MF2 seen profile:          s(x) = 1 - exp(-R Phi(x)),  Phi(x) = int_x^inf lambda(xi)/xi dxi.
MF5 growth:                1/R = int lambda(x)(1 - s(x)) / ln(xM) dx      (solved for R by bisection).
MF3 revisits of primes:    age a ~ Exp(1), discovery height x0 ~ lambda(1-s)/ln, Lambda = R (Phi(x0 e^-a) - Phi(x0)),
                           revisits ~ Poisson(Lambda); G(k) = P(1 + revisits >= k).
MF4 small values:          c(j) = G(j-2) * (1 + eps(j)), eps(j) measured (2q family; input).
Usage: python3 mf.py occ_dump.bin [beta] [mode]  mode = fixed (start from measured c) | perturb (start from perturbed c)
"""
import sys, numpy as np

occ = np.fromfile(sys.argv[1], dtype=np.uint32).astype(np.float64)
beta = float(sys.argv[2]) if len(sys.argv) > 2 else 0.81
mode = sys.argv[3] if len(sys.argv) > 3 else "fixed"
Mtrue = occ[3]
D = 3000
V = len(occ) - 1
rng = np.random.default_rng(1)

# ---- measured inputs -------------------------------------------------------
isP = np.ones(V + 1, bool); isP[:2] = False
for i in range(2, int(V ** 0.5) + 1):
    if isP[i]: isP[i * i::i] = False
c_meas = occ[:D + 1] / Mtrue
pocc = occ[isP]
pocc = pocc[pocc > 0]
G_meas = np.array([(pocc >= k).sum() for k in range(0, D + 1)], float) / Mtrue  # G_meas[k] = T_k / T_1
eps = np.zeros(D + 1)
for j in range(4, D + 1):
    if G_meas[j - 2] > 0: eps[j] = c_meas[j] / G_meas[j - 2] - 1
seen = occ > 0
Xf_meas = np.argmin(seen[1:]) + 1
print(f"# M={Mtrue:.0f}  measured: X_f/M={Xf_meas / Mtrue:.3f} max/M={V / Mtrue:.2f} c(4)={c_meas[4]:.4f} c(5)={c_meas[5]:.4f} c(6)={c_meas[6]:.4f}")

# ---- random integers for K(Y) ---------------------------------------------
L = 400000; Y0 = 10 ** 9
Ys = np.arange(Y0, Y0 + L)
divmask = {}  # d -> boolean mask of Y divisible by d
for d in range(3, D + 1):
    m = np.zeros(L, bool); start = (-Y0) % d; m[start::d] = True; divmask[d] = m
# primality of Ys (to exclude primes: they produce small values)
sm = np.ones(L, bool)
for p in np.flatnonzero(isP[:int((Y0 + L) ** 0.5) + 1]):
    sm[(-Y0) % p::p] = False
Yprime = sm  # True if no factor <= sqrt -> prime

def K_of_Y(c):
    K = np.zeros(L)
    for d in range(3, D + 1):
        if c[d] != 0: K[divmask[d]] += c[d]
    return K

def kappa_small(c):
    k = np.zeros(D + 1)
    for d in range(3, D + 1):
        k[d::d] += c[d]
    return k

dx = 0.02; X = np.arange(0, 150, dx); NX = len(X)

def solve(c, M, verbose=False):
    K = K_of_Y(c)[~Yprime]
    hK, _ = np.histogram(K, bins=NX, range=(0, NX * dx)); lawK = hK / hK.sum()
    kap = kappa_small(c)
    # first guess R from data scale; iterate R and r
    R = 2000.0
    for it in range(30):
        r = beta * R
        sig = c[3:] / r; sig_tot = sig.sum()
        lam = np.zeros(NX)
        idx = np.minimum((kap[3:] / dx).astype(int), NX - 1)
        np.add.at(lam, idx, sig)
        # bulk terms: distribution of current bulk heights ~ lam itself (stationary); iterate twice
        bulk = lawK.copy()
        for _ in range(5):
            pr = 1.0 / np.log(np.maximum(X * M, 3.0))
            w_comp = (1 - sig_tot) * (bulk * (1 - pr)).sum()
            lam_new = lam.copy() + w_comp * lawK
            lam_new[0] += (1 - sig_tot) * (bulk * pr).sum()  # bulk primes -> small values
            bulk = lam_new / lam_new.sum()
        lamd = lam_new / dx  # density per unit x per step
        Phi = np.concatenate([np.cumsum((lamd / np.maximum(X, dx / 2) * dx)[::-1])[::-1][1:], [0]])
        def rate(Rv):
            s = 1 - np.exp(-Rv * Phi)
            return (lamd * (1 - s) / np.log(np.maximum(X * M, 3.0)) * dx)[X > 0.5].sum()
        lo, hi = 1.0, 1e7
        for _ in range(80):
            mid = (lo * hi) ** 0.5
            if 1.0 / mid > rate(mid): lo = mid
            else: hi = mid
        Rn = (lo * hi) ** 0.5
        if abs(Rn - R) / R < 1e-4: R = Rn; break
        R = Rn
    s = 1 - np.exp(-R * Phi)
    # frontier statistics: X_f where expected number of unseen integers below x reaches 1; max where expected landings above x over all time ~ 1
    unseen_cum = np.cumsum((1 - s) * M * dx)
    xf = X[np.argmax(unseen_cum >= 1)]
    tail = np.cumsum((lamd * dx)[::-1])[::-1]  # landings per step above x
    xmax = X[np.argmax(tail * R * M < 1)]
    # revisits (MF3) by Monte Carlo
    p0 = lamd * (1 - s) / np.log(np.maximum(X * M, 3.0)); p0 = np.clip(p0, 0, None); p0[X < 0.5] = 0; p0 /= p0.sum()
    n = 400000
    x0 = X[rng.choice(NX, size=n, p=p0)] + dx * rng.random(n)
    a = rng.exponential(1.0, n)
    xa = x0 * np.exp(-a)
    PhiI = lambda x: np.interp(x, X, Phi)
    Lam = R * (PhiI(xa) - PhiI(x0))
    rev = rng.poisson(np.minimum(Lam, 1e7))
    cnt = 1 + rev
    G = np.array([(cnt >= k).mean() for k in range(0, D + 1)])
    c_new = np.zeros(D + 1); c_new[3] = 1.0
    for j in range(4, D + 1): c_new[j] = G[j - 2] * (1 + eps[j])
    return dict(R=R, r=beta * R, xf=xf, xmax=xmax, s=s, lam=lamd, G=G, c_new=c_new, sig_tot=sig_tot)

def report(tag, c, out):
    print(f"{tag}: R=dN/dM={out['R']:.0f} r=N/M={out['r']:.0f} X_f/M={out['xf']:.2f} max/M={out['xmax']:.2f} "
          f"G2={out['G'][2]:.4f} c(4..6)=({c[4]:.4f},{c[5]:.4f},{c[6]:.4f}) -> new ({out['c_new'][4]:.4f},{out['c_new'][5]:.4f},{out['c_new'][6]:.4f}) "
          f"c(20)={c[20]:.4f}->{out['c_new'][20]:.4f} c(100)={c[100]:.4f}->{out['c_new'][100]:.4f} small-term share={out['sig_tot']:.4f}", flush=True)

if __name__ == "__main__":
    Ms = [float(x) for x in (sys.argv[4].split(",") if len(sys.argv) > 4 else [str(Mtrue)])]
    for M in Ms:
        c = c_meas.copy()
        if mode == "perturb":
            c[4:] = c[4:] * np.clip(1 + 0.25 * np.random.default_rng(5).standard_normal(D - 3), 0.3, 2)  # +-25% noise
            c[4:60] *= 0.8                                                                               # and -20% on j < 60
        for it in range(12):
            out = solve(c, M)
            report(f"M={M:.0f} it={it}", c, out)
            diff = np.abs(out['c_new'][4:200] - c[4:200]).max()
            c = 0.5 * c + 0.5 * out['c_new']; c[3] = 1.0
            if diff < 2e-3: break
        np.save(f"mf_c_M{int(M)}_{mode}.npy", c)
        # seen profile comparison (only meaningful at the measured M)
        if abs(M - Mtrue) < 1:
            yb = [8, 10, 12, 14, 16, 18, 20, 25, 30]
            meas = []
            for x in yb:
                lo, hi = int(x * Mtrue), int((x + 0.1) * Mtrue)
                meas.append(seen[lo:min(hi, V)].mean() if lo < V else 0.0)
            pred = [np.interp(x + 0.05, X, out['s']) for x in yb]
            print("seen profile  y/M: " + " ".join(f"{x}" for x in yb))
            print("  measured     : " + " ".join(f"{m:.3f}" for m in meas))
            print("  MF predicted : " + " ".join(f"{p:.3f}" for p in pred))
            Gm = G_meas
            print("G(k) k=2,3,5,10,20,50,100,1000: meas " + " ".join(f"{Gm[k]:.4f}" for k in [2, 3, 5, 10, 20, 50, 100, 1000]))
            print("                               MF   " + " ".join(f"{out['G'][k]:.4f}" for k in [2, 3, 5, 10, 20, 50, 100, 1000]))
