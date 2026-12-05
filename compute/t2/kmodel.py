# Test: landing height F(n+1)/M equals K(F(n)) = sum_{d|F(n)} occ(d)/M (exact up to time drift).
# Mean-field claim: for a bulk term y, K(y) is distributed like K(Y) for a random integer Y of the same size.
import numpy as np
F=np.fromfile('../data/f100000000.bin',dtype=np.uint32).astype(np.int64)
N=len(F)-1
occ=np.bincount(F); V=len(occ); M=occ[3]
W=int(F.max())+1
c=np.zeros(W+1,np.int64)
for d in np.nonzero(occ)[0]:
    c[d::d]+=occ[d]
# actual: terms in last 2% window, bulk (F(n) >= 2048)
lo=int(0.98*N); y=F[lo:N]; nxt=F[lo+1:N+1]
bulk=y>=2048
xs_act=nxt[bulk]/M
# random integers with same size distribution: y*(1+u) jitter -> new random integer of same size
rng=np.random.default_rng(1)
Y=(y[bulk]*(0.95+0.1*rng.random(bulk.sum()))).astype(np.int64)
Y=np.clip(Y,1,W)
xs_rnd=c[Y]/M
qs=[0.1,0.25,0.5,0.75,0.9,0.99,0.999]
print("quantiles of landing/M: actual successors vs K(random integer of same size)")
print(" q     actual  random")
for q in qs: print(f"{q:5}  {np.quantile(xs_act,q):7.3f} {np.quantile(xs_rnd,q):7.3f}")
Xf=np.argmin(np.bincount(F,minlength=W+2)[1:]>0)+1
print("P(>=Xf/M=%.2f): actual %.4f random %.4f"%(Xf/M,np.mean(xs_act>=Xf/M),np.mean(xs_rnd>=Xf/M)))
# Predict revisit intensity of a seen prime at height x (units of M) from the landing law alone:
# Lambda(x) = (n/M)/a * E[ int_x^{x0} lam(xi)/xi dxi ],  x0 = discovery height (law of landings >= Xf, conditioned >= x)
lam_samples=nxt[lo-lo:]/M  # all landings in window (incl. atoms), per step
lam_samples=(F[lo+1:N+1]/M)
grid=np.linspace(0,40,4001); h,_=np.histogram(lam_samples,bins=grid); dens=h/len(lam_samples)/(grid[1]-grid[0])
mid=(grid[1:]+grid[:-1])/2
cum=np.concatenate([[0],np.cumsum(dens/np.maximum(mid,1e-9)*(grid[1]-grid[0]))])  # int_0^xi lam/xi
def I(a,b): 
    ia=np.searchsorted(grid,a); ib=np.searchsorted(grid,b); return cum[ib]-cum[ia]
xf=Xf/M; nM=N/M; aM=0.79
# discovery heights: landings that are first occurrences in window
seen_before=np.zeros(W+2,bool)
# approximate discovery law by landings >= xf (discoveries are >= Xf)
disc=lam_samples[lam_samples>=xf]
print("n/M=%.0f  Xf/M=%.2f"%(nM,xf))
for r in [1.15,1.45,1.8,2.25,2.75,3.5]:
    x=r*xf; d0=disc[disc>=x]
    if len(d0)==0: continue
    L=np.mean([I(x,z) for z in d0[::max(1,len(d0)//2000)]])*nM/aM
    print(f"x/Xf={r}: predicted Lambda={L:.3f}")
