#!/usr/bin/env python3
"""Effective survival bound for the closed proj_S system, general finite S (notes/07_proj23.md §5).
Classes = exponent vectors e in N^k (k=|S|), s(e) = prod p^e_p, height |e|.
 run lemma:      h(t) <= r(Pi(t)+1)+1,  r = J(P)-1 (longest run of integers sharing a factor with P)
 interval lemma: #{y in (x,x+L]: Omega_S(y) >= H} <= eps_H L + N_H,  eps_H = sum_{|e|=H} 1/s(e), N_H = #{|e|=H}
 weighted lemma: Phi(theta) <= (N_H (zeta-1) + pmin^-theta (L_H+1)) / (1 - eps_H zeta),  eps_H zeta < 1
 low visits:     L_H <= min(sum_{0<|e|<H} B(e), Phi(theta') * sum_{0<|e|<H} s(e)^theta')
 size:           N <= Phi X^theta,  X least X >= M with M + zeta Phi X^theta <= X.
usage: boundS.py 2,3        (prints Phi table and N-bound for several M)"""
import sys, math, itertools
from functools import lru_cache
S=[int(x) for x in sys.argv[1].split(',')] if len(sys.argv)>1 else [2,3]
k=len(S); P=math.prod(S); pmin=min(S)
def jacob(P):
    best=0; run=0
    for y in range(1,2*P+2):
        if math.gcd(y,P)>1: run+=1; best=max(best,run)
        else: run=0
    return best
r=jacob(P)
HMAX={1:200,2:60,3:24}.get(k,14)
vecs=[e for e in itertools.product(range(HMAX),repeat=k) if sum(e)<HMAX]
vecs.sort(key=sum)
B={}; Q={}   # Q(e)=sum_{f<=e} B(f)
def q(e): return Q.get(e,0.0) if min(e)>=0 else 0.0
for e in vecs:
    if sum(e)==0: B[e]=0.0; Q[e]=0.0; continue
    # strict down-set sum via inclusion-exclusion over the unit cube below e
    tot=0.0
    for sub in itertools.product((0,1),repeat=k):
        if sum(sub)==0: continue
        f=tuple(e[i]-sub[i] for i in range(k))
        if min(f)<0: continue
        tot+=(-1)**(sum(sub)+1)*q(f)
    B[e]=(r*(tot+1)+1)/(1+0)   # h(t) <= r(Pi+1)+1 with Pi <= strict down-set total of B
    Q[e]=tot+B[e]
def s(e): return math.prod(p**x for p,x in zip(S,e))
@lru_cache(None)
def LB(H): return sum(B[e] for e in vecs if 0<sum(e)<H)
@lru_cache(None)
def Sth(th,H): return sum(s(e)**th for e in vecs if 0<sum(e)<H)
@lru_cache(None)
def eps(H): return sum(1/s(e) for e in vecs if sum(e)==H) if H<HMAX else float('inf')
def NH(H): return math.comb(H+k-1,k-1)
def zeta(th): return math.prod(1/(1-p**-th) for p in S)
GRID=[j/100 for j in range(1,101)]+[0.005,0.0025,0.001]
def phis(rounds=4):
    known={}
    for _ in range(rounds):
        new={}
        for th in GRID:
            z=zeta(th); best=float('inf')
            for H in range(1,HMAX):
                e=eps(H)
                if e*z>=1: continue
                Lh=LB(H)
                for th2,P2 in known.items(): Lh=min(Lh,P2*Sth(th2,H))
                val=(NH(H)*(z-1)+pmin**-th*(Lh+1))/(1-e*z)
                best=min(best,val)
            if best<float('inf'): new[th]=best
        known=new
    return known
def f(M,known):
    best=(float('inf'),None)
    for th,Pp in known.items():
        if th>=1: continue
        z=zeta(th); lo=M; hi=max(M,1.0)
        while M+Pp*z*hi**th>hi: hi*=2
        for _ in range(100):
            mid=(lo+hi)/2
            if M+Pp*z*mid**th<=mid: hi=mid
            else: lo=mid
        N=Pp*hi**th
        if N<best[0]: best=(N,th)
    return best
if __name__=="__main__":
    known=phis()
    print("S",S,"run r",r,"HMAX",HMAX)
    for th in [1.0,0.5,0.25,0.1,0.01,0.001]:
        if th in known: print(f"  Phi({th}) <= {known[th]:.4g}")
    for e10 in [3,6,10,20,50,100,300]:
        M=10.0**e10; lm=math.log(M)
        N,th=f(M,known)
        lower=lm**k/(math.factorial(k)*math.prod(math.log(p) for p in S))
        print(f"  M=1e{e10}: N <= {N:.3e} (theta={th})  N/(ln M)^k = {N/lm**k:.3g}   distinct-class lower bound ~ {lower:.0f}")
