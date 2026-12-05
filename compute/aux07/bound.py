#!/usr/bin/env python3
"""Effective survival bound for the closed proj_{2,3} system (notes/07_proj23.md, Theorem E).
For theta in (0,1], H >= 1 with eps_H*zeta_theta < 1:
  B(t) = 3*(sum_{1<u|t,u<t} B(u) + 1) + 1          (visits to a class of height < H)
  L_H  = sum_{1 < t, ht(t) < H} B(t)
  eps_H = sum_{i+j=H} 2^-i 3^-j,  zeta_theta = 1/((1-2^-theta)(1-3^-theta))
  Phi  = ((H+1)(zeta-1) + (L_H+1) 2^-theta) / (1 - eps_H*zeta)
  X    = least X >= M with M + Phi*zeta*X^theta <= X
  N   <= Phi * X^theta.
Prints f(M) = min over a grid of (theta,H)."""
import math
from functools import lru_cache
@lru_cache(None)
def B(a,b):
    if (a,b)==(0,0): return 0
    pi=sum(B(i,j) for i in range(a+1) for j in range(b+1) if (i,j)!=(a,b))
    return 3*(pi+1)+1
def L(H): return sum(B(a,b) for a in range(H) for b in range(H) if 0<a+b<H)
def eps(H): return sum(2.0**-i*3.0**-(H-i) for i in range(H+1))
def zeta(t): return 1/((1-2**-t)*(1-3**-t))
def f(M):
    best=(float('inf'),None)
    for H in range(1,40):
        LH=L(H)
        for k in range(1,400):
            th=k/400
            z=zeta(th); e=eps(H)
            if e*z>=1: continue
            Phi=((H+1)*(z-1)+(LH+1)*2**-th)/(1-e*z)
            # solve X = M + Phi z X^th by iteration from above
            lo=M; hi=max(M,1.0)
            if th>=1: continue
            while M+Phi*z*hi**th>hi: hi*=2
            for _ in range(200):
                mid=(lo+hi)/2
                if M+Phi*z*mid**th<=mid: hi=mid
                else: lo=mid
            N=Phi*hi**th
            if N<best[0]: best=(N,(th,H))
    return best
if __name__=="__main__":
    for H in range(1,9): print("H",H,"L_H",L(H),"eps_H %.4f"%eps(H))
    for e10 in [3,6,10,20,50,100,200,400,1000]:
        M=10.0**e10
        N,(th,H)=f(M)
        lm=math.log(M)
        print(f"M=1e{e10}: N <= {N:.3e}  theta={th} H={H}   N/(ln M)^k: k=2 {N/lm**2:.2e}  log N/log ln M = {math.log(N)/math.log(lm):.2f}")
