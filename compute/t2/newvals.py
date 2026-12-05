import numpy as np
F=np.fromfile('../data/f100000000.bin',dtype=np.uint32)
M=int(F.max())+1
isp=np.ones(M,bool); isp[:2]=False
for i in range(2,int(M**.5)+1):
    if isp[i]: isp[i*i::i]=False
# first occurrence index of each value
first=np.full(M,-1,np.int64)
idx=np.arange(len(F),dtype=np.int64)
# reverse assignment gives first occurrence
first[F[::-1]]=idx[::-1]
vals=np.nonzero(first>=0)[0]
fo=first[vals]
order=np.argsort(fo); vals=vals[order]; fo=fo[order]
for N in [10**4,10**5,10**6,10**7,10**8]:
    sel=fo<=N; v=vals[sel]
    mx=F[:N+1].max()
    newp=isp[v].sum()
    # expected primes among new values ~ sum 1/ln v
    exp=(1/np.log(np.maximum(v,3))).sum()
    print(f"N={N:.0e} D={sel.sum()} logD/logN={np.log(sel.sum())/np.log(N):.3f} max={mx} log max/logN={np.log(mx)/np.log(N):.3f} newprimes={newp} sum1/ln={exp:.0f} ratio={newp/exp:.3f} odd frac of new={np.mean(v%2==1):.3f}")
