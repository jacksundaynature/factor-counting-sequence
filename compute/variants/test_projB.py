"""Numerical checks of the lemmas behind Theorem B (notes/05_variants.md, section 3) in proj_S.
Unconditional forms (no CF assumption):
 (L1) the k-th term coprime to P is followed by k;
 (L2u) for every T and class s: delta*(h+Pi) - phi(P) <= Pi + B, where h = # s-visits after T,
       Pi = # visits after T to proper subclasses of s, B = # s-visits after T whose output is coprime to P;
 (L3) consecutive s-visits with no proper-subclass visit in between have consecutive outputs;
 (L4) output of an s-visit at time n > T is <= K_T(s) + U_T(s)  (U_T = visits after T to classes dividing s)."""
import sys, math
from functools import reduce
S=[int(t) for t in sys.argv[1].split(',')]; N=int(sys.argv[2])
P=reduce(lambda a,b:a*b,S,1); phi=reduce(lambda a,p:a*(p-1),S,1); delta=phi/P
def g(x):
    r=1
    for p in S:
        while x%p==0: x//=p; r*=p
    return r
def divs(s):
    ds=[1]
    for p in S:
        e=0; t=s
        while t%p==0: t//=p; e+=1
        ds=[d*p**k for d in ds for k in range(e+1)]
    return ds
a=[1]; cl=[1]; clsocc={1:1}
for n in range(N):
    s=cl[-1]; y=sum(clsocc.get(d,0) for d in divs(s))
    a.append(y); c=g(y); cl.append(c); clsocc[c]=clsocc.get(c,0)+1
# L1
k=0; bad1=0
for n in range(N):
    if cl[n]==1:
        k+=1
        if a[n+1]!=k: bad1+=1
print("L1 violations:",bad1)
# L3 and L2u, L4 for a sample of T and s
import random
random.seed(1); bad2=bad3=bad4=0; tests=0
classes=sorted(set(cl))
for T in [0,10,100,1000,N//10,N//3,N//2]:
    for s in [c for c in classes if c>1][:200]:
        ds=set(divs(s)); KT=sum(1 for j in range(T+1) if cl[j] in ds)
        h=Pi=B=0; K=KT; last=None
        for n in range(T+1,N):
            if cl[n] in ds:
                K+=1
                if cl[n]==s:
                    h+=1
                    if math.gcd(a[n+1],P)==1: B+=1
                    if a[n+1]!=K: bad4+=1
                    if last is not None and last[1]==Pi and a[n+1]!=last[0]+1: bad3+=1
                    last=(a[n+1],Pi)
                else: Pi+=1
        tests+=1
        if delta*(h+Pi)-phi > Pi+B+1e-9: bad2+=1
print("tests",tests,"L2u violations",bad2,"L3 violations",bad3,"L4 (output == running counter) violations",bad4)
