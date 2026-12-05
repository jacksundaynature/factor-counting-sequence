#!/usr/bin/env python3
"""Bootstrapped effective bound (notes/07_proj23.md, Theorem E').
Phi(theta) := sup over surviving orbit segments of sum_s h(s) s^-theta.
Lemma 4: Phi(theta) <= ((H+1)(zeta-1) + 2^-theta (L_H+1)) / (1 - eps_H zeta)   if eps_H zeta < 1,
Lemma 5: L_H <= min( sum_{0<ht<H} B(t),  min_{theta'} Phi(theta') * sum_{0<ht(t)<H} t^theta' ).
Iterate to a fixed point, then N <= Phi(theta) X^theta with X = least X >= M, M + zeta Phi X^theta <= X."""
import math
from functools import lru_cache
from bound import B, eps, zeta
GRID=[k/100 for k in range(1,101)]+[0.005,0.0025,0.001]
@lru_cache(None)
def Sth(th,H): return sum((2**a*3**b)**th for a in range(H) for b in range(H) if 0<a+b<H)
@lru_cache(None)
def LB(H): return sum(B(a,b) for a in range(H) for b in range(H) if 0<a+b<H)
def phis(rounds=4,Hmax=45):
    known={}
    for r in range(rounds):
        new={}
        for th in GRID:
            z=zeta(th); best=float('inf')
            for H in range(1,Hmax):
                e=eps(H)
                if e*z>=1: continue
                Lh=float(LB(H)) if H<25 else float('inf')
                for th2,P2 in known.items():
                    if P2*Sth(th2,H)>=Lh: continue
                    Lh=min(Lh,P2*Sth(th2,H))
                if Lh==float('inf'): continue
                val=((H+1)*(z-1)+2**-th*(Lh+1))/(1-e*z)
                best=min(best,val)
            new[th]=best
        known={k:v for k,v in new.items() if v<float('inf')}
    return known
def f(M,known):
    best=(float('inf'),None)
    for th,P in known.items():
        if th>=1: continue
        z=zeta(th); lo=M; hi=max(M,1.0)
        while M+P*z*hi**th>hi: hi*=2
        for _ in range(100):
            mid=(lo+hi)/2
            if M+P*z*mid**th<=mid: hi=mid
            else: lo=mid
        N=P*hi**th
        if N<best[0]: best=(N,th)
    return best
if __name__=="__main__":
    known=phis()
    for th in [1.0,0.5,0.25,0.1,0.05,0.02,0.01,0.005]:
        if th in known: print(f"Phi({th}) <= {known[th]:.4g}   theta^2*Phi={th*th*known[th]:.3g}")
    for e10 in [2,3,6,10,20,50,100,200,300]:
        M=10.0**e10; lm=math.log(M)
        N,th=f(M,known)
        print(f"M=1e{e10}: N <= {N:.3e} (theta={th})  N/((ln M)^2 ln ln M) = {N/(lm**2*math.log(lm)):.1f}   lower bound ~{lm**2/(2*math.log(2)*math.log(3)):.0f}")
