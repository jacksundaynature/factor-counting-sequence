#!/usr/bin/env python3
"""Independent check of 05 §11.2 (Theorem T2, tree world): simulate, locate tau_k (first time a(t)=L_k after
values reach U_k), verify I_k(a),(b),(c) and that epoch k visits only [L_k, U_{k+1}]."""
import sys
NMAX=int(float(sys.argv[1])) if len(sys.argv)>1 else 2_000_000
U={-1:12,0:16}; d={0:4,1:8}
U[1]=U[0]+d[1]
for k in range(1,40):
    d[k+1]=2*d[k-1]; U[k+1]=U[k]+d[k+1]
occ=[0]*(U[30]+5)
def count(y):
    s=0
    while y>=1: s+=occ[y]; y//=2
    return s
a=[1]; occ[1]=1
taus={}
k=1; maxv=1
fails=[]
epochvals={}
while len(a)<NMAX:
    x=a[-1]
    c=count(x)
    # before appending c, check whether c==L_k starts epoch k (time of term c is len(a))
    if c==U[k-1]+1 and maxv==U[k] and k not in taus:
        t=len(a); taus[k]=t
        # I_k with counts before tau_k (occ excludes the new term)
        vals=set(range(1,maxv+1))
        if maxv!=U[k] or any(occ[v]==0 for v in range(1,U[k]+1)): fails.append((k,'a'))
        if any(count(w)!=U[k-1] for w in range(U[k-1]+1,U[k])) or count(U[k])!=U[k-1]+1: fails.append((k,'b'))
        if k>=1:
            if count(U[k-2])!=U[k-1] or count(U[k-1])!=U[k]: fails.append((k,'c1'))
            for r in range(1,d[k-1]):
                if count(U[k-2]+r)!=U[k-1]+2**(r.bit_length())-1: fails.append((k,'c2',r)); break
        k+=1
        if U[k]>len(occ)-5: break
    a.append(c); occ[c]+=1; maxv=max(maxv,c)
    if len(taus)>=1:
        kk=max(taus)
        lo,hi=U[kk-1]+1,U[kk+1]
        if not(lo<=c<=hi): fails.append(('range',kk,c))
print("epochs checked:",sorted(taus.items())[:3],"... last",max(taus),"U",U[max(taus)],"tau",taus[max(taus)])
print("failures:",fails[:5],len(fails))
