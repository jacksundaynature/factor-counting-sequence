# Numerical test of the Step-1 counting inequality of Theorem F on the real prefix:
# for every value v: #{x in (c_T(v), c_N(v)] : Omega(x) < K} <= P(v) + x(v) (+1),
# with h,P counted in (T,N], x(v) = #{t in (T,N]: F(t)=v, Omega(F(t+1)) < K}.
import numpy as np, sys
N=int(float(sys.argv[1])); T=int(float(sys.argv[2])); K=int(sys.argv[3])
F=np.fromfile('../data/f10000000.bin',dtype=np.uint32)[:N+2].astype(np.int64)
W=int(F.max())+2
spf=np.zeros(W+1,np.int64)
for i in range(2,W+1):
    if spf[i]==0: spf[i::i][spf[i::i]==0]=i
Om=np.zeros(W+1,np.int64)
for x in range(2,W+1): Om[x]=Om[x//spf[x]]+1
occT=np.bincount(F[:T+1],minlength=W+1); occN=np.bincount(F[:N+1],minlength=W+1)
cT=np.zeros(W+1,np.int64); cN=np.zeros(W+1,np.int64)
for d in np.nonzero(occN)[0]:
    cT[d::d]+=occT[d]; cN[d::d]+=occN[d]
h=occN-occT
P=np.zeros(W+1,np.int64)
for e in np.nonzero(h)[0]:
    if e>1: P[2*e::e]+=h[e]
small=(Om<K).astype(np.int64); cs=np.cumsum(small)
ts=np.arange(T+1,N+1); ex=ts[Om[F[ts+1]]<K]
xv=np.bincount(F[ex],minlength=W+1)
vals=np.nonzero(h)[0]; vals=vals[vals>=2]
lhs=cs[np.minimum(cN[vals],W)]-cs[np.minimum(cT[vals],W)]
rhs=P[vals]+xv[vals]+1
print("N",N,"T",T,"K",K,"values tested",len(vals),"violations",int((lhs>rhs).sum()),"exceptional X",len(ex),"of",N-T)
