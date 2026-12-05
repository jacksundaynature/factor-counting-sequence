import numpy as np, sys
from collections import defaultdict, Counter
N=int(sys.argv[1]) if len(sys.argv)>1 else 10**6
F=np.fromfile('../data/f10000000.bin',dtype=np.uint32)[:N+1].astype(np.int64)
M=int(F.max())+2
spf=np.zeros(M+1,dtype=np.int64)
isp=np.ones(M+1,bool); isp[:2]=False
for i in range(2,int(M**.5)+1):
    if isp[i]: isp[i*i::i]=False
occ=Counter(); first={}
newprime_pred=[]  # (n, p, predecessor v, occurrence index of v)
seen_occ_v=Counter()
for n in range(N):
    v=int(F[n]); occ[v]+=1
    w=int(F[n+1])
    if w not in first:
        first[w]=n+1
        if isp[w]: newprime_pred.append((n+1,w,v,occ[v]))
print("new primes:",len(newprime_pred))
print("first 40:",newprime_pred[:40])
print("last 20:",newprime_pred[-20:])
# predecessor occurrence index distribution
c=Counter(min(x[3],10) for x in newprime_pred); print("pred occ idx dist",sorted(c.items()))
# is predecessor's occurrence its first?
