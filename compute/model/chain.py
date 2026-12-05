"""Chain: landing law (decade 1e8, stationary in rho = landing/X_f) -> Lambda(x) at N=1e9 -> Poisson-blind G(k) -> c(4), c(5).
notes/06_model.md §2.4(e).  Deep region x<1 uses the measured profile (all integers there are seen and have >= ~10 hits)."""
import numpy as np, math
xs=np.arange(1.0,6.01,0.25)
disc=np.array([1,0.998,0.957,0.82,0.623,0.43,0.279,0.175,0.104,0.0601,0.0333,0.0174,0.00853,0.00383,0.00148,0.000493,0.000129,2.89e-05,4.54e-06,6.99e-07,1.16e-07])
rev=np.array([0.0616,0.0315,0.0145,0.00602,0.00235,0.000862,0.000303,0.000104,3.36e-05,1.04e-05,2.99e-06,8.16e-07,1.91e-07,2.8e-08,2.24e-09,1.12e-09,0,0,0,0,0])
nd,nr=8584052,891415948; S=(nd*disc+nr*rev)/(nd+nr)
g=np.linspace(1,6,5001); Sg=np.exp(np.interp(g,xs,np.log(np.maximum(S,1e-12)))); psi=-np.gradient(Sg,g)
beta,NX,Xf=0.87,211.9,4719317
def Lam(x):
    m=g>=x; r=g[m]; return NX/beta*np.trapezoid(psi[m]*(x/r)**(1/beta-1)/r,r) if m.sum()>1 else 0.0
# measured deep profile x<1 (all integers)
X={}
for l in open('out/pois_1e9_hist.tsv'):
    if l.startswith('#'): continue
    r=l.split('\t')
    if r[1]!='all': continue
    h=np.array(list(map(int,r[3:])),float); X[float(r[0])]=h/h.sum()
def Pge(k,x,lam=None):
    if x<1.0:
        d=X[min(X,key=lambda z:abs(z-x))]; return d[k:].sum()
    return 1-sum(math.exp(-lam)*lam**j/math.factorial(j) for j in range(k))
grid=np.arange(0.005,6,0.01); lam={x:Lam(x) for x in grid if x>=1}
w=1/np.log(grid*Xf)
def G(k): 
    num=sum(wi*Pge(k,x,lam.get(x)) for x,wi in zip(grid,w)); den=sum(wi*Pge(1,x,lam.get(x)) for x,wi in zip(grid,w)); return num/den
Gs={k:G(k) for k in [2,3,4,5,10]}
print("chain-predicted G(k):",{k:round(v,4) for k,v in Gs.items()}, " actual 1e9: G2 .8264 G3 .7416 G4 .6868 G5 .6467 G10 .5309")
