#!/usr/bin/env python3
"""Referee check of 05 §12 (Theorems D3, D) on the real prefix (N=1e6)."""
import numpy as np
F=np.fromfile('../data/f1000000.bin',dtype=np.uint32).astype(np.int64)
N=len(F)-1
def primes_of(x):
    ps=[];p=2
    while p*p<=x:
        if x%p==0:
            ps.append(p)
            while x%p==0: x//=p
        p+=1
    if x>1: ps.append(x)
    return ps
first={}
for t,v in enumerate(F):
    if v not in first: first[int(v)]=t
# D3
ts=[t for t in range(N+1) if F[t]==3]
bad=0; badord=0; seenall=0
for m,t in enumerate(ts,1):
    if m<3: continue
    x=int(F[t-1])
    if first[x]!=t-1: bad+=1
    if min(primes_of(x))<=m: bad+=1
    if not t-1>ts[m-2]: badord+=1
    if any(first.get(w,10**12)>=t-1 for w in range(2,m+1)): seenall+=1
xs=[int(F[t-1]) for t in ts[2:]]
print("D3: threes",len(ts),"violations first/rough",bad,"order t_m-1>t_{m-1}",badord,"[2,m] not all seen before t_m-1",seenall,"distinct",len(set(xs))==len(xs))
# D: for z, n_z, v in 3..10
for z in [10,20,40]:
    nz=max(first[w] for w in range(2,z+1))
    for v in range(3,11):
        viol=0; cnt=0; xsv=[]
        for n in range(nz+1,N):
            if F[n+1]==v:
                x=int(F[n])
                if x<=z: continue
                cnt+=1; xsv.append(x)
                nd=sum(1 for d in range(2,z+1) if x%d==0)
                k=int((F[:n+1]==x).sum()) if cnt<=200 else None
                if nd>v-3: viol+=1
        print(f"D: z={z} n_z={nz} v={v}: tested {cnt}, viol(divisors in [2,z] > v-3) {viol}, distinct {len(set(xsv))==len(xsv)}")
