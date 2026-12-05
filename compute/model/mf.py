"""mf.py -- deterministic mean-field ("fluid") model of the factor-counting sequence (notes/06_model.md §2.6).

State: occ(j) for small j <= DS (individually); expected hits Lam_b per integer on log-bins of y > DS.
Closure (04 §18.5, MF1-MF5):
  MF1  a bulk term Y lands at M*K(Y), K(Y) = sum_{d|Y, 3<=d<=DS} c(d), c = occ/M, Y a random integer
       (fixed sample).  If K(Y) = 0 (Y = p, 2p, pq with large primes) the landing is small ("atom").
       A small term v = k+2 (successor of a prime's k-th occurrence; weight T_k) lands at M*K(v).
       Fraction of steps with a small term s = sigma0/(1+sigma0), sigma0 = P(K(Y)=0).
  MF2  every landing marks one integer: Lam_b += landings in bin / #integers in bin  (Poisson-blind).
  MF3  T_k = #primes with >= k occurrences = sum_b pi_b P(Poi(Lam_b) >= k) + small primes.
  MF4  occ(j) = T_{j-2} + (bulk hits on j) + 1 (4-family);  2q-terms neglected.
  MF5  M = T_1 (each seen prime is followed by one 3).
No fitted parameter.  Initial condition: the true prefix at N0.
usage: python3 mf.py N0 Nend datafile out.tsv [DS] [nsample]
"""
import numpy as np, math, sys
N0=int(float(sys.argv[1])); NE=int(float(sys.argv[2])); fn=sys.argv[3]; out=sys.argv[4]
DS=int(sys.argv[5]) if len(sys.argv)>5 else 3000
NS=int(sys.argv[6]) if len(sys.argv)>6 else 200000
EPS=int(sys.argv[7]) if len(sys.argv)>7 else 0
TWOQ=int(sys.argv[8]) if len(sys.argv)>8 else 0  # 1: add the 2q family (merged q/2q hit process, Poisson-blind)   # 1: keep the measured 2q/composite excess eps(j)=c(j)-G(j-2) of N0 fixed
rng=np.random.default_rng(12345)
lg=np.array([math.lgamma(k+1) for k in range(DS+2)])
# ---- sample of random integers and their divisors in [3, DS]
Y=rng.integers(10**6,10**8,size=NS)
rows=[];cols=[]
for d in range(3,DS+1):
    idx=np.nonzero(Y%d==0)[0]
    if len(idx): rows.append(idx); cols.append(np.full(len(idx),d))
rows=np.concatenate(rows); cols=np.concatenate(cols)
hasdiv=np.zeros(NS,bool); hasdiv[rows]=True
sigma0=1-hasdiv.mean(); s=sigma0/(1+sigma0)
# divisors of small v
vdiv=[[d for d in range(3,v+1) if v%d==0] for v in range(DS+1)]
# small primes
sp=np.ones(DS+1,bool); sp[:2]=False
for i in range(2,int(DS**.5)+1):
    if sp[i]: sp[i*i::i]=False
# ---- bins for y > DS
YMAX=4e9; NB=3000
edges=np.unique(np.floor(np.geomspace(DS+1,YMAX,NB+1)).astype(np.int64))
nb=len(edges)-1; nint=(edges[1:]-edges[:-1]).astype(float)
def li(x): # offset log integral approx via numerical integration of 1/log
    return x/np.log(x)*(1+1/np.log(x)+2/np.log(x)**2)
pib=np.maximum(li(edges[1:].astype(float))-li(edges[:-1].astype(float)),0)
# ---- initial condition from the true prefix
if 'occ_' in fn:   # an occ dump (occdump.c) of the prefix F(0..N0)
    occ_all=np.fromfile(fn,dtype=np.uint32).astype(np.int64); F=None
else:
    F=np.fromfile(fn,dtype=np.uint32,count=N0+1).astype(np.int64)
    occ_all=np.bincount(F)
occs=np.zeros(DS+1); m=min(DS+1,len(occ_all)); occs[:m]=occ_all[:m]
bulk_small=np.zeros(DS+1)   # bulk hits accumulated on small integers (beyond atoms)
Lam=np.zeros(nb)
cs=np.concatenate([[0],np.cumsum(occ_all[1:].astype(float))])  # cumulative occ
for b in range(nb):
    lo,hi=edges[b],edges[b+1]
    if lo>=len(occ_all): break
    hi2=min(hi,len(occ_all))
    Lam[b]=occ_all[lo:hi2].sum()/(hi-lo)
del F
ymid=np.sqrt(edges[:-1].astype(float)*edges[1:])
def twoq(Lam,K,nsmallprimes):
    """U_r (r = 1..K): expected #primes q whose r-th merged hit on {q, 2q} is a hit on 2q; that hit produces the
    small value 3 + r (04 §18.7).  Path of q in the stationary frontier frame: q, now at height y, earlier had the
    cumulative intensities (Lam(xi), Lam(2 xi)) for xi from infinity down to y (current-time profile).
    U_r = sum over xi-bins of Pi(xi) * |dLam(2xi)| * P(Poi(Lam(xi)+Lam(2xi)) = r-1),  Pi(xi) = #primes below xi."""
    L2=np.exp(np.interp(np.log(2*ymid),np.log(ymid),np.log(np.maximum(Lam,1e-300))))
    L2[2*ymid>ymid[-1]]=0
    dL2=np.maximum(L2-np.append(L2[1:],0),0)
    Pi=nsmallprimes+np.cumsum(pib)
    tot=Lam+L2
    U=np.zeros(K+1)
    sel=np.nonzero((dL2>0)&(tot<K+12*math.sqrt(K)+50)&(tot>0))[0]
    if len(sel):
        L=tot[sel][:,None]; k=np.arange(K+1)[None,:]
        pmf=np.exp(-L+k*np.log(L)-lg[:K+1][None,:])      # P(Poi = k)
        U[1:]=(Pi[sel]*dL2[sel])[None,:].dot(pmf[:,:K])[0]  # r-1 = k
    return U
def Tk(Lam,occs,K,weights=None):
    """T_k, k=0..K: small primes by their occ, bulk bins by Poisson."""
    T=np.zeros(K+1)
    wts=pib if weights is None else weights
    if occs is not None:
        po=occs[sp].astype(int)
        T+=np.array([(po>=k).sum() for k in range(K+1)])
    big=Lam>K+12*math.sqrt(K)+50
    T+=wts[big].sum()
    sel=np.nonzero(~big & (Lam>0))[0]
    if len(sel):
        L=Lam[sel][:,None]; k=np.arange(K+1)[None,:]
        logpmf=-L+k*np.log(L)-lg[:K+1][None,:]
        cdf=np.cumsum(np.exp(logpmf),axis=1)     # P(Poi <= k)
        pge=np.empty_like(cdf); pge[:,0]=1; pge[:,1:]=1-cdf[:,:-1]
        T+=(wts[sel][:,None]*np.clip(pge,0,1)).sum(axis=0)
    return T
K=DS
T=Tk(Lam,occs,K)
eps0=np.zeros(DS+1)
if EPS:
    eps0[3:]=(occs[3:]-T[1:DS-1]-1)/T[1]
    eps0[3]=0
N=N0
f=open(out,'w')
f.write(f"# mf.py N0={N0} DS={DS} NS={NS} EPS={EPS} TWOQ={TWOQ} sigma0={sigma0:.4f} s={s:.4f}\n")
f.write("N\tM\tXf\tD\tc4\tc5\tc6\tc10\tc100\tG2\tG3\tG10\tXf/M\tdisc_P(rho>=2)\tdisc_P(rho>=3)\tdisc_median_rho\n")
nextck=N0
dt_frac=0.004
while N<NE:
    M=T[1]
    c=occs/M
    Kb=np.bincount(rows,weights=c[cols],minlength=NS)
    Kpos=Kb[hasdiv]
    Kv=np.array([sum(c[d] for d in vdiv[v]) for v in range(DS+1)])
    wv=np.zeros(DS+1); wv[3:]=T[1:DS-1]; wv/=wv.sum()
    dN=dt_frac*N
    nbulk=dN*(1-s)*(1-sigma0); nsmall=dN*s
    h=np.concatenate([M*Kpos, M*Kv[3:]])
    w=np.concatenate([np.full(len(Kpos),nbulk/len(Kpos)), nsmall*wv[3:]])
    # deposit
    small=h<=DS
    hi=np.floor(h[small]).astype(int); np.add.at(bulk_small,hi,w[small])
    b=np.searchsorted(edges,h[~small],side='right')-1
    ok=(b>=0)&(b<nb)
    dep=np.bincount(b[ok],weights=w[~small][ok],minlength=nb)
    disc_b=dep*np.exp(-Lam/2-dep/nint/2)  # expected discoveries in bin (unseen prob at mid-step)
    Lam+=dep/nint
    N+=dN
    T=Tk(Lam,occs,K)
    # small occ: atoms + bulk hits + 4-family
    occs[3:]=T[1:DS-1]+bulk_small[3:]+1+eps0[3:]*T[1]
    if TWOQ:
        U=twoq(Lam,K,sp.sum()); occs[4:]+=U[1:DS-2]
    occs[3]=T[1]
    occs[1]=2; occs[2]=1
    if N>=nextck:
        M=T[1]
        # X_f: first small j with occ<0.5, else bin where cumulative expected unseen reaches 0.5
        zs=np.nonzero(occs[3:]<0.5)[0]
        if len(zs): Xf=zs[0]+3
        else:
            cu=np.cumsum(nint*np.exp(-Lam)); bb=np.searchsorted(cu,0.5); Xf=edges[min(bb,nb-1)]
        rho=ymid/Xf; dw=disc_b/disc_b.sum(); rho2=dw[rho>=2].sum(); rho3=dw[rho>=3].sum(); cw=np.cumsum(dw); rmed=rho[np.searchsorted(cw,0.5)]
        D=(occs[1:]>0.5).sum()+(nint*(1-np.exp(-Lam))).sum()
        f.write(f"{N:.4g}\t{M:.1f}\t{Xf}\t{D:.0f}\t{occs[4]/M:.4f}\t{occs[5]/M:.4f}\t{occs[6]/M:.4f}\t{occs[10]/M:.4f}\t{occs[100]/M:.4f}\t{T[2]/T[1]:.4f}\t{T[3]/T[1]:.4f}\t{T[10]/T[1]:.4f}\t{Xf/M:.2f}\t{rho2:.3f}\t{rho3:.3f}\t{rmed:.2f}\n")
        f.flush()
        nextck*=10**0.25
f.close()
