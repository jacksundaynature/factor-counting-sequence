# R2.H1 of oeis-a369713: for all n>1 and all factorizations x of n, (-1)^(|x|-1) mu(x, {n}) >= 0.
# Factorizations of n = prod p_i^{a_i} <-> multisets of nonzero exponent vectors summing to a.
# Order: transitive closure of merging two factors (= grouping). mu(x,top) by the column recurrence.
import sys, itertools
from sympy import primerange
def vec_parts(rem, lo):
    # multisets of nonzero vectors (sorted, each >= lo lexicographically) summing to rem
    if not any(rem): yield (); return
    for a in itertools.product(*[range(r+1) for r in rem]):
        if not any(a) or a < lo: continue
        for rest in vec_parts(tuple(r-x for r,x in zip(rem,a)), a):
            yield (a,)+rest
def check(sig):
    P=list(vec_parts(tuple(sig),(0,)*len(sig)))
    idx={p:i for i,p in enumerate(P)}
    def merges(x):
        out=set()
        for i in range(len(x)):
            for j in range(i+1,len(x)):
                y=list(x[:i]+x[i+1:j]+x[j+1:])+[tuple(u+v for u,v in zip(x[i],x[j]))]
                out.add(tuple(sorted(y)))
        return out
    order=sorted(P,key=len); up={}; mu={}
    for x in order:
        m=0
        for y in merges(x): m|=(1<<idx[y])|up[y]
        up[x]=m
        if len(x)==1: mu[x]=1; continue
        s=0; mm=m
        while mm:
            b=mm&-mm; s+=mu[P[b.bit_length()-1]]; mm^=b
        mu[x]=-s
    bad=[(x,mu[x]) for x in P if (-1)**(len(x)-1)*mu[x]<0]
    return len(P),bad
LIM=int(sys.argv[1])
pr=list(primerange(2,100))
sigs=[]
def gen(prefix,maxe,n,i):
    if prefix: sigs.append((n,tuple(prefix)))
    e=1
    while e<=maxe and n*pr[i]**e<=LIM:
        gen(prefix+[e],e,n*pr[i]**e,i+1); e+=1
gen([],60,1,0)
sigs.sort()
for n,sig in sigs:
    if sum(sig)<10: continue   # tiny cases: quick, but skip noise
    size,bad=check(sig)
    if bad:
        print("FAIL n=%d sig=%s size=%d nbad=%d first=%s"%(n,sig,size,len(bad),bad[0]),flush=True)
print("done up to",LIM)
