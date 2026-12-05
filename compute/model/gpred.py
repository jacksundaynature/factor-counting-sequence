"""Prediction of G(k) for primes from the all-integer profile (Poisson-blind model), notes/06_model.md Part 2."""
import numpy as np, math, sys
def pmf(k,lam): return np.exp(-lam+k*np.log(max(lam,1e-300))-np.array([math.lgamma(j+1) for j in k]))
for tag in sys.argv[1:]:
    X={};P={}
    for l in open(f'out/pois_{tag}_hist.tsv'):
        if l.startswith('#'): continue
        r=l.split('\t'); x=float(r[0]); h=np.array(list(map(int,r[3:])),float)
        (P if r[1]=='prime' else X)[x]=h
    k=np.arange(31); Ks=[2,3,5,10,20]
    act=sum(P.values()); seen=act[1:].sum()
    A=[act[kk:].sum()/seen for kk in Ks]
    # model 1: Poisson(Lambda_bin) everywhere x>=0.75, empirical (all integers) below
    num=np.zeros(len(Ks)); den=0; numB=np.zeros(len(Ks)); denB=0
    for x,h in X.items():
        npr=P.get(x,np.zeros(31)).sum()
        if npr==0: continue
        lam=(h*k).sum()/h.sum()
        if x>=0.75: d=pmf(k,lam); d[-1]=max(0,1-d[:-1].sum())
        else: d=h/h.sum()
        den+=npr*(1-d[0]); num+=npr*np.array([d[kk:].sum() for kk in Ks])
    Pm=num/den
    print(f"{tag}: G(k) k={Ks}\n  actual primes : "+" ".join(f"{a:.4f}" for a in A)+"\n  Poisson-blind : "+" ".join(f"{a:.4f}" for a in Pm))
