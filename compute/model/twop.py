"""2p-events in the Poisson-blind frontier-frame model (notes/06_model.md, Part 2).
Lambda*(x): mean multiplicity of integers at x = y/X_f(N) (fine bins, out/pois_<tag>_hist.tsv).
Model: hits on p and on 2p are independent Poisson processes; at an earlier time the pair sits at (xi, 2 xi), xi >= x,
with cumulative intensities u = L(xi), v = L(2 xi) (stationary profile in the frontier frame).
A(i,r) = P(the i-th hit of 2p happens while p has exactly r hits) = int u^r e^-u/r! * v^(i-1) e^-v/(i-1)! dv  along xi: inf -> x.
Prediction: c(v) - G(v-2) = sum_{i>=1, r>=0, i+r = v-3} sum_p A_p(i,r) / m3.  Actual from occ: c(v) = m(v)/m(3), G = T_k/T_1."""
import numpy as np, math, sys
tag=sys.argv[1]
X={};P={}
for l in open(f'out/pois_{tag}_hist.tsv'):
    if l.startswith('#'): continue
    r=l.split('\t'); x=float(r[0]); h=np.array(list(map(int,r[3:])),float)
    (P if r[1]=='prime' else X)[x]=h
k=np.arange(31)
xs=np.array(sorted(X)); lam=np.array([(X[x]*k).sum()/X[x].sum() for x in xs])
npr=np.array([P[x].sum() if x in P else 0 for x in xs])
lam=np.maximum(lam,1e-12)
def L(z):  # log-linear interpolation, 0 beyond max
    return np.exp(np.interp(z,xs,np.log(lam),left=np.log(lam[0]),right=-60))
# primes' G for reference
act=sum(P.values()); seen=act[1:].sum()
G={kk:act[kk:].sum()/seen for kk in range(2,8)}
m3=(npr*(1-np.exp(-lam))).sum()
def A(i,r,x):
    xi=np.linspace(x,x+6,3001)[::-1]  # from far (large xi) to x
    u=L(xi); v=L(2*xi)
    f=u**r*np.exp(-u)/math.factorial(r)*v**(i-1)*np.exp(-v)/math.factorial(i-1)
    return np.sum(0.5*(f[1:]+f[:-1])*np.diff(v))
sel=xs>=0.3
res={}
for vv in range(4,9):
    tot=0
    for i in range(1,vv-2):
        r=vv-3-i
        tot+=sum(n*A(i,r,x) for x,n in zip(xs[sel],npr[sel]) if n>0)
    res[vv]=tot/m3
print(f"{tag}: predicted c(v)-G(v-2) from independent Poisson p/2p:", {v:round(res[v],4) for v in res})
