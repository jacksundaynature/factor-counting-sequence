"""Check of the unconditional form of Step 1' (bootstrapped density bound, notes/05 section 3.3) in proj_S.
For a bound X on classes let A_X = {m : g(m) < X}, which has density d_X = delta * sum_{s<X} 1/s.
For every T and class s, with h, Pi = visits after T to s and to proper subclasses of s, and
B = # s-visits after T whose output m has g(m) < X:
    #(A_X in (K_T(s), K_T(s)+h+Pi]) <= Pi + B          (exact counting statement)
and #(A_X in any interval of length H) >= d_X*H - nX*phi(P)."""
import sys, math
from functools import reduce
S=[int(t) for t in sys.argv[1].split(',')]; N=int(sys.argv[2]); X=int(sys.argv[3])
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
small=[s for s in range(1,X) if g(s)==s]; dX=delta*sum(1/s for s in small); nX=len(small)
a=[1]; cl=[1]; occ={1:1}
for n in range(N):
    y=sum(occ.get(d,0) for d in divs(cl[-1])); a.append(y); c=g(y); cl.append(c); occ[c]=occ.get(c,0)+1
bad=bad2=tests=0
for T in [0,100,N//10,N//2]:
    for s in sorted(set(cl))[:150]:
        ds=set(divs(s)); KT=sum(1 for j in range(T+1) if cl[j] in ds)
        h=Pi=B=0
        for n in range(T+1,N):
            if cl[n] in ds:
                if cl[n]==s:
                    h+=1
                    if g(a[n+1])<X: B+=1
                else: Pi+=1
        cnt=sum(1 for m in range(KT+1,KT+h+Pi+1) if g(m)<X)
        tests+=1
        if cnt>Pi+B: bad+=1
        if cnt< dX*(h+Pi)-nX*phi-1e-9: bad2+=1
print("S",S,"X",X,"d_X=%.4f"%dX,"tests",tests,"counting violations",bad,"density-bound violations",bad2)
