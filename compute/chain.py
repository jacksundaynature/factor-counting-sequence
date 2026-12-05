"""chain.py -- Theorem F Step 2 (notes/04 §23.3) as an abstract inequality.
For non-negative h, a on [1, V] with h(v) <= kappa * sum_{d | v, 1 < d < v} h(d) + a(v), the maximal h is linear in a, so the worst
case over a >= 0 is a point mass a = delta_u (u >= 2), for which h(u w) = Gamma(w), Gamma(1) = 1,
Gamma(w) = kappa * sum_{w' | w, w' < w} Gamma(w').  Claims tested (H_x = harmonic number, kappa H_V < 1):
  C1: sum_{v<=V} h(v)/v <= (sum_{v<=V} a(v)/v) / (1 - kappa H_V)
  C2: sum_{v<=V} h(v)   <= V * S_V,      S_x = (sum_{v<=x} a(v)/v) / (1 - kappa H_x)
  C3: h(d)              <= d * S_d       for every d <= V
For a = delta_u these read: C1: sum_{w<=V/u} Gamma(w)/w <= 1/(1-kappa H_V); C2: sum_{w<=V/u} Gamma(w) <= (V/u)/(1-kappa H_V);
C3: Gamma(w)/w <= 1/(1-kappa H_{uw}).  Also a = constant 1 (all v >= 2) computed directly.
Usage: python3 chain.py V
"""
import sys, numpy as np
V = int(sys.argv[1])
H = np.cumsum(1.0 / np.arange(1, V + 1)); H = np.concatenate([[0], H])  # H[x]
def gamma(kappa):
    G = np.zeros(V + 1); S = np.zeros(V + 1); G[1] = 1.0
    S[2::1] += 0  # placeholder
    S[2::1][::1]  # noop
    S2 = np.zeros(V + 1); S2[2::1] = 0
    acc = np.zeros(V + 1); acc[2::1] = 0
    acc[2:] += 0
    acc[np.arange(2, V + 1)] += G[1]  # w' = 1 divides every w >= 2
    for w in range(2, V + 1):
        G[w] = kappa * acc[w]
        if 2 * w <= V: acc[2 * w::w] += G[w]
    return G
print("V\ttheta=kappa*H_V\tC1 worst ratio (u=2)\tC2 worst ratio over u\tC3 worst ratio over w (u=2)\tC1 ratio a=const\tC2 ratio a=const\tC3 worst a=const")
for theta in [0.1, 0.5, 0.9, 0.99]:
    kappa = theta / H[V]
    G = gamma(kappa)
    w = np.arange(1, V + 1)
    cumGw = np.cumsum(G[1:] / w); cumG = np.cumsum(G[1:])
    lim = 1 / (1 - kappa * H[V])
    W = V // 2
    c1 = cumGw[W - 1] / lim
    # C2 over all u >= 2: W = V // u
    us = np.arange(2, V + 1); Ws = V // us
    c2 = np.max(cumG[Ws - 1] / (Ws / (1 - kappa * H[V])))
    # C3 for u = 2: Gamma(w)/w <= 1/(1 - kappa H_{2w})
    ww = np.arange(1, W + 1)
    c3 = np.max((G[1:W + 1] / ww) * (1 - kappa * H[2 * ww]))
    # a = constant 1 on [2, V] (and a(1) = 0): h = maximal solution, direct recursion
    h = np.zeros(V + 1); acc = np.zeros(V + 1)
    for v in range(2, V + 1):
        h[v] = kappa * acc[v] + 1.0
        if 2 * v <= V: acc[2 * v::v] += h[v]
    asum = np.cumsum(np.concatenate([[0, 0], 1.0 / np.arange(2, V + 1)]))  # sum_{v<=x} a(v)/v
    S = asum / (1 - kappa * H)
    r1 = (h[1:] / np.arange(1, V + 1)).sum() / (asum[V] / (1 - kappa * H[V]))
    r2 = h.sum() / (V * S[V])
    dd = np.arange(2, V + 1); r3 = np.max(h[2:] / (dd * S[2:]))
    print(f"{V}\t{theta}\t{c1:.4f}\t{c2:.4f}\t{c3:.4f}\t{r1:.4f}\t{r2:.4f}\t{r3:.4f}", flush=True)
