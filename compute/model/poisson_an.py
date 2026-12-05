"""Analysis of Poisson-blindness (notes/06_model.md Part 2): reads out/pois_<N>_hist.tsv, _pair.tsv."""
import numpy as np, sys, math
class _P:
    @staticmethod
    def pmf(k,lam):
        import numpy as np, math
        k=np.asarray(k); return np.exp(-lam+k*np.log(lam if lam>0 else 1e-300)-np.array([math.lgamma(j+1) for j in k]))
poisson=_P()
tag=sys.argv[1]
rows=[l.rstrip('\n').split('\t') for l in open(f'out/pois_{tag}_hist.tsv') if not l.startswith('#')]
X={};P={}
for r in rows:
    x=float(r[0]); h=np.array(list(map(int,r[3:])),float)
    (P if r[1]=='prime' else X)[x]=h
xs=sorted(X)
k=np.arange(31)
print(f"== {tag}: Poisson test (all integers), bins of width 0.01 aggregated to 0.25")
print("x-range     n_int    Lambda   var/mean  P0obs  P0pois  P1obs  P1pois  P2obs  P2pois  P3obs P3pois  maxdev(P_k)")
for lo in np.arange(0.5,3.75,0.25):
    sel=[x for x in xs if lo<=x<lo+0.25]
    # mixture of Poisson over fine bins: compare aggregated observed hist with aggregated Poisson(mean per fine bin)
    obs=sum(X[x] for x in sel); n=obs.sum()
    pred=sum(X[x].sum()*poisson.pmf(k,(X[x]*k).sum()/X[x].sum()) for x in sel)
    lam=(obs*k).sum()/n; var=(obs*k*k).sum()/n-lam**2
    o=obs/n; p=pred/n
    print(f"[{lo:.2f},{lo+.25:.2f}) {n:9.0f} {lam:8.3f} {var/lam:8.3f}  "+"  ".join(f"{o[j]:.4f} {p[j]:.4f}" for j in range(4))+f"  {np.abs(o[:20]-p[:20]).max():.5f}")
# primes vs all: P(m=k|seen) in each 0.25 range
print("primes vs all: mean occ and P(occ=1 | seen)")
for lo in np.arange(0.75,3.25,0.25):
    sel=[x for x in xs if lo<=x<lo+0.25 and x in P]
    a=sum(X[x] for x in sel); p=sum(P[x] for x in sel)
    print(f"[{lo:.2f},{lo+.25:.2f}) all: mean {(a*k).sum()/a.sum():.4f} P1|s {a[1]/a[1:].sum():.4f} | primes(n={p.sum():.0f}): mean {(p*k).sum()/p.sum():.4f} P1|s {p[1]/p[1:].sum():.4f}")
# pair independence
pr=[l.rstrip('\n').split('\t') for l in open(f'out/pois_{tag}_pair.tsv') if not l.startswith('x')]
print("pair independence: ratio P(both seen)/(P(a seen)P(b seen)) and P(b seen|a unseen)/P(b seen|a seen)")
for kind in ['y,2y','y,y+1']:
    for lo in np.arange(0.75,2.75,0.25):
        a=np.zeros(4)
        for r in pr:
            if r[1]==kind and lo<=float(r[0])<lo+0.25: a+=np.array(list(map(float,r[2:])))
        n=a.sum(); pa=(a[2]+a[3])/n; pb=(a[1]+a[3])/n
        if n==0 or pb==0: continue
        print(f"  {kind:6s} [{lo:.2f},{lo+.25:.2f}) P(a)={pa:.4f} P(b)={pb:.4f} ratio={a[3]/n/(pa*pb):.4f}  P(b|a=0)/P(b|a=1)={(a[1]/(a[0]+a[1]))/(a[3]/(a[2]+a[3])) if a[2]+a[3]>0 else float('nan'):.4f}")
