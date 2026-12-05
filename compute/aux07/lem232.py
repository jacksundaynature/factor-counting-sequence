#!/usr/bin/env python3
"""Referee check of the combinatorial core of Lemma 23.2 (notes/04 §27 STEP 2) at small scale:
 (a) if Omega(m) >= K and K' <= K, the product d of the K' smallest prime factors of m (with mult.)
     satisfies d <= m^{K'/K};
 (b) #{m in (x,x+L] : Omega(m) >= K} <= sum_{d <= (x+L)^{K'/K}, Omega(d)=K'} (floor-count of multiples of d in (x,x+L]).
 (c) Rankin: sum_{Omega(d)=K', P+(d)<=y} 1/d <= z^{-K'} prod_{p<=y} (1-z/p)^{-1}, z=1.9."""
import random, math
def fac(m):
    out=[];p=2
    while p*p<=m:
        while m%p==0: out.append(p); m//=p
        p+=1
    if m>1: out.append(m)
    return out
random.seed(3); bad=[0,0,0]; tests=[0,0,0]
for _ in range(20000):
    m=random.randint(2,10**7); f=fac(m); K=len(f)
    for Kp in range(1,K+1):
        tests[0]+=1
        if math.prod(f[:Kp])>m**(Kp/K)*(1+1e-12): bad[0]+=1
for _ in range(300):
    x=random.randint(0,10**6); L=random.randint(50,3000); K=random.randint(3,9); Kp=random.randint(1,K)
    lhs=sum(1 for m in range(x+1,x+L+1) if len(fac(m))>=K)
    lim=int((x+L)**(Kp/K))
    rhs=sum((x+L)//d-x//d for d in range(2,lim+1) if len(fac(d))==Kp)
    tests[1]+=1
    if lhs>rhs: bad[1]+=1
primes=[p for p in range(2,3000) if len(fac(p))==1]
for Kp in range(1,8):
    for y in [50,300,3000]:
        ps=[p for p in primes if p<=y]
        # exact sum via DP over primes (truncate d <= 1e7 is not needed: compute series exactly by generating function in t)
        coef=[0.0]*(Kp+1); coef[0]=1.0
        for p in ps:
            new=coef[:]
            for k in range(1,Kp+1):
                s=0.0; pk=1.0
                for j in range(1,k+1):
                    pk/=p; s+=coef[k-j]*pk
                new[k]=coef[k]+s
            coef=new
        rank=1.9**-Kp*math.prod(1/(1-1.9/p) for p in ps)
        tests[2]+=1
        if coef[Kp]>rank: bad[2]+=1
print("tests",tests,"violations",bad)
