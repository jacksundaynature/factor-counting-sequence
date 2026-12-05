"""Independent computation (notes/05) of the Moebius function of the factorization poset of n,
literally as in statements/oeis-a369713.lean: elements = multisets of factors >= 2 with product n;
x <= y iff y is obtained from x by grouping blocks (Refines x y); mu(top)=1,
mu(x) = -sum_{y: x != y, Refines x y} mu(y).  Works with exponent shapes (poset depends only on them).
Usage: python3 mu_ind.py e1 e2 ...   (exponent shape)"""
import sys
from math import factorial
from collections import Counter
sys.setrecursionlimit(100000)

def vec_divisors(shape):
    res=[()]
    for e in shape:
        res=[r+(i,) for r in res for i in range(e+1)]
    return [d for d in res if any(d)]

def factorizations(shape):
    """multisets of nonzero vectors summing to shape, as sorted tuples (non-increasing)."""
    divs=sorted(vec_divisors(shape),reverse=True)
    out=[]
    def rec(rem, maxd, acc):
        if not any(rem): out.append(tuple(acc)); return
        for d in divs:
            if d>maxd: continue
            if all(di<=ri for di,ri in zip(d,rem)):
                rec(tuple(r-di for r,di in zip(rem,d)), d, acc+[d])
    rec(tuple(shape), max(divs), [])
    return out

def add(a,b): return tuple(x+y for x,y in zip(a,b))

def moebius(shape):
    F=factorizations(shape)
    idx={f:i for i,f in enumerate(F)}
    # merges: one step coarsenings (merge two parts). Refines = reflexive-transitive closure of merges.
    order=sorted(range(len(F)), key=lambda i: len(F[i]))   # fewer parts = coarser, processed first
    up=[0]*len(F); mu=[0]*len(F)
    for i in order:
        f=F[i]; u=1<<i
        k=len(f)
        seen=set()
        for a in range(k):
            for b in range(a+1,k):
                g=list(f[:a])+list(f[a+1:b])+list(f[b+1:])+[add(f[a],f[b])]
                g=tuple(sorted(g,reverse=True))
                if g in seen: continue
                seen.add(g); u|=up[idx[g]]
        up[i]=u
        if k==1: mu[i]=1
        else:
            s=0; v=u&~(1<<i)
            while v:
                lb=v&-v; j=lb.bit_length()-1; s+=mu[j]; v^=lb
            mu[i]=-s
    return F,mu

def ordcount(f):
    c=Counter(f); r=factorial(len(f))
    for m in c.values(): r//=factorial(m)
    return r

if __name__=="__main__":
    shape=tuple(int(a) for a in sys.argv[1:])
    F,mu=moebius(shape)
    S=sum(abs(m) for m in mu); H=sum(ordcount(f) for f in F)
    viol=[(f,m) for f,m in zip(F,mu) if (-1)**(len(f)+1)*m<0]
    Lviol=[(f,m) for f,m in zip(F,mu) if abs(m)>ordcount(f)]
    mx=max((abs(m)/ordcount(f),f) for f,m in zip(F,mu) if len(f)>1) if len(F)>1 else None
    print("shape",shape,"#P",len(F),"S",S,"H",H,"H1-viol",len(viol),"L-viol",len(Lviol),"max|mu|/ord (non-top)",mx[0] if mx else None)
    for f,m in viol[:5]: print("  H1 viol: parts",len(f),"mu",m,f)
