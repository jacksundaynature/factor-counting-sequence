# Test of the sweeping-counter independence model: seen(y) predicted = 1 - prod_{v: s1(v)<=y<=c(v)} (1 - theta_v),
# theta_v = occ(v)/(c(v)-s1(v)+1). Compare with actual seen indicator, binned in y/M.
import numpy as np, sys
N=int(float(sys.argv[1])); fn=sys.argv[2]
F=np.fromfile(fn,dtype=np.uint32)[:N+1].astype(np.int64)
occ=np.bincount(F); V=len(occ)
M=occ[3]
first=np.full(V,-1,np.int64); idx=np.arange(len(F)); first[F[::-1]]=idx[::-1]
vals=np.nonzero(occ)[0]; vals=vals[vals>=3]
# counter c_N(v)=sum_{d|v} occ(d) for v<V
c=np.zeros(V,np.int64)
for d in np.nonzero(occ)[0]:
    c[d::d]+=occ[d]
s1=np.zeros(V,np.int64); ok=first[vals]+1<=N; vv=vals[ok]
s1[vv]=F[first[vv]+1]
W=int(max(c[vv].max(),F.max()))+2
acc=np.zeros(W+1)
for thr in [1]:
    pass
cv=c[vv]; a=s1[vv]; b=np.minimum(cv,W-1)
mult=occ[vv].astype(float)
# successors so far lie in [a, c_{N-1}(v)] ~ [a, cv]; theta over range
rng=(b-a+1).astype(float)
theta=np.clip(mult/rng,0,0.999999)
lw=np.log1p(-theta)
np.add.at(acc,a,lw); np.add.at(acc,b+1,-lw)
logprod=np.cumsum(acc)[:W]
pred=1-np.exp(logprod)
seen=np.zeros(W,bool); seen[np.nonzero(occ)[0][np.nonzero(occ)[0]<W]]=True
print("N",N,"M",M,"Xf/M",np.argmin(seen[1:])/M if not seen[1:].all() else None,"max/M",F.max()/M)
print(" y/M   seen   predicted")
for x in [0.5,1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,28,32]:
    lo=int(x*M); hi=int(x*M*1.1)
    if hi>=W: break
    print(f"{x:5.1f}  {seen[lo:hi].mean():.3f}  {pred[lo:hi].mean():.3f}")
# decomposition of hazard -log(1-pred) by class of v
for cut in [100,1000,10000]:
    sel=vv<cut
    acc2=np.zeros(W+1); np.add.at(acc2,a[sel],lw[sel]); np.add.at(acc2,b[sel]+1,-lw[sel]); lp=np.cumsum(acc2)[:W]
    out=[]
    for x in [4,6,8,10,12,16]:
        lo=int(x*M); hi=int(x*M*1.1)
        if hi<W: out.append(f"x={x}: {-lp[lo:hi].mean():.2f}/{-logprod[lo:hi].mean():.2f}")
    print("hazard from v<",cut,":",out)
# small-value mean-field: kappa = c/M, theta = occ/c
sm=[v for v in range(3,40) if occ[v]>0]
print("v, c(v)=occ/M, kappa=c_N(v)/M, theta=occ/c_N:")
print([(v,round(occ[v]/M,3),round(c[v]/M,3),round(occ[v]/c[v],3)) for v in sm[:25]])
