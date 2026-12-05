"""Sweep all exponent shapes (non-increasing) with minimal n <= LIMIT: H1 (R2) violations, L, and R2.H2 literally:
S(n) <= 1 + sum_{d|n, 1<d<n} S(d), S = signed sum sum_x (-1)^(|x|+1) mu(x)."""
import sys, itertools, time
from mu_ind import moebius, ordcount
LIMIT=int(sys.argv[1])
P=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def shapes(limit):
    out=[]
    def rec(i,maxe,n,acc):
        if acc: out.append((n,tuple(acc)))
        for e in range(1,maxe+1):
            m=n*P[i]**e
            if m>limit: break
            rec(i+1,e,m,acc+[e])
    rec(0,64,1,[]); return sorted(out)
cache={}
def stats(shape):
    if shape in cache: return cache[shape]
    F,mu=moebius(shape)
    signed=sum((-1)**(len(f)+1)*m for f,m in zip(F,mu))
    absS=sum(abs(m) for m in mu)
    v=[(len(f),m) for f,m in zip(F,mu) if (-1)**(len(f)+1)*m<0]
    Lv=sum(1 for f,m in zip(F,mu) if abs(m)>ordcount(f))
    H=sum(ordcount(f) for f in F)
    cache[shape]=(signed,absS,v,Lv,H,len(F)); return cache[shape]
def norm(sh): return tuple(sorted((e for e in sh if e),reverse=True))
t0=time.time()
for n,sh in shapes(LIMIT):
    signed,absS,v,Lv,H,np_=stats(sh)
    rhs=1+sum(stats(norm(d))[0] for d in itertools.product(*[range(e+1) for e in sh]) if any(d) and d!=sh)
    flag=[]
    if v: flag.append("H1viol=%d"%len(v))
    if Lv: flag.append("Lviol=%d"%Lv)
    if signed>rhs: flag.append("H2viol S=%d rhs=%d"%(signed,rhs))
    if flag or n>LIMIT//4: print(n,sh,"#P",np_,"S",absS,"signed",signed,"H2rhs",rhs,"H",H," ".join(flag),flush=True)
print("done shapes",len(cache),"time %.0fs"%(time.time()-t0))
