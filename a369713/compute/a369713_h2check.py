# R2.H2 of oeis-a369713: S(n) <= 1 + sum_{d | n, 1<d<n} S(d), S(m) = sum_x (-1)^(|x|-1) mu_m(x, top).
import sys, itertools
sys.setrecursionlimit(10000)
exec(open('compute/a369713_signcheck.py').read().split('LIM=')[0])
from functools import lru_cache
@lru_cache(maxsize=None)
def T(sig):
    P=list(vec_parts(tuple(sig),(0,)*len(sig)))
    idx={p:i for i,p in enumerate(P)}
    def merges(x):
        out=set()
        for i in range(len(x)):
            for j in range(i+1,len(x)):
                y=list(x[:i]+x[i+1:j]+x[j+1:])+[tuple(u+v for u,v in zip(x[i],x[j]))]
                out.add(tuple(sorted(y)))
        return out
    up={}; mu={}
    for x in sorted(P,key=len):
        m=0
        for y in merges(x): m|=(1<<idx[y])|up[y]
        up[x]=m
        if len(x)==1: mu[x]=1; continue
        s=0; mm=m
        while mm:
            b=mm&-mm; s+=mu[P[b.bit_length()-1]]; mm^=b
        mu[x]=-s
    return sum((-1)**(len(x)-1)*v for x,v in mu.items())
def norm(b): return tuple(sorted([e for e in b if e],reverse=True))
MAXO=int(sys.argv[1])
def sigs(maxo):
    out=[]
    def g(pre,mx,rem):
        if pre: out.append(tuple(pre))
        for e in range(min(mx,rem),0,-1): g(pre+[e],e,rem-e)
    g([],maxo,maxo); return out
for a in sorted(sigs(MAXO),key=lambda s:(sum(s),s)):
    if sum(a)<2: continue
    rhs=1
    for b in itertools.product(*[range(e+1) for e in a]):
        if any(b) and b!=a: rhs+=T(norm(b))
    lhs=T(a)
    flag = "FAIL" if lhs>rhs else ""
    print(a,lhs,rhs,flag,flush=True)
