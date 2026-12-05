import numpy as np
from collections import Counter
F=np.fromfile('../data/f1000000.bin',dtype=np.uint32).astype(np.int64)
N=len(F)-1
# records
rec=[];mx=0
for i,x in enumerate(F):
    if x>mx: mx=x; rec.append((i,int(x)))
print("records count",len(rec),"last",rec[-5:])
# predecessor of record: tau
def tau(n):
    c=0;i=1
    while i*i<=n:
        if n%i==0: c+=1 if i*i==n else 2
        i+=1
    return c
print("tau of predecessor of last 15 records:",[(int(F[i-1]),tau(int(F[i-1]))) for i,_ in rec[-15:]])
# gaps between 3s
pos=np.nonzero(F==3)[0]; g=np.diff(pos)
print("3-gaps: mean",g.mean(),"median",np.median(g),"max",g.max(), "quantiles",np.quantile(g,[.1,.5,.9,.99]))
# Omega distribution of terms
M=int(F.max())+1
Om=np.zeros(M,np.int64); rem=np.arange(M)
for p in range(2,M):
    if p*p>=M: break
    if Om[p]==0 and all(p%q for q in range(2,int(p**.5)+1)):
        pk=p
        while pk<M:
            Om[pk::pk]+=1; pk*=p
# remaining big prime factor
tmp=np.arange(M).copy()
big=np.ones(M,bool)
# simpler: compute Omega by trial using spf sieve
spf=np.zeros(M,np.int64)
for i in range(2,M):
    if spf[i]==0:
        spf[i::i][spf[i::i]==0]=i
Om=np.zeros(M,np.int64)
for x in range(2,M):
    Om[x]=Om[x//spf[x]]+1
o=Om[F[2:]]
print("Omega of terms distribution (last half):",sorted(Counter(o[len(o)//2:].tolist()).items()))
print("fraction prime terms last half",np.mean(o[len(o)//2:]==1))
