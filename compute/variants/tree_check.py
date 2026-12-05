"""Check the epoch invariant I_k of the tree world (notes/05 §11.2) along the simulation.
U_{k0-1}=16, U_{k0}=24, then window lengths d_{k+2} = 2 d_k (d: 4,8,8,16,16,...).
At tau_k (first term of sweep k: value L_k = U_{k-1}+1 at a time when count(L_k) = L_k - 1):
  values = [1, U_k]; count(w) = U_{k-1} for w in [L_k, U_k - 1]; count(U_k) = L_k (occurrences before tau_k);
  every value of W_{k-1} = [U_{k-2}+1, U_{k-1}] has its last occurrence before tau_k."""
import sys
N=int(sys.argv[1])
a=[1]; occ={1:1}; x=1
for n in range(N):
    s=0; y=x
    while y: s+=occ.get(y,0); y>>=1
    x=s; a.append(x); occ[x]=occ.get(x,0)+1
last={}
for t,v in enumerate(a): last[v]=t
U=[16,24]; d=[4,8]
while U[-1]<max(a): d.append(2*d[-2]); U.append(U[-1]+d[-1])
def cnt(y,o):
    s=0
    while y: s+=o.get(y,0); y>>=1
    return s
o={}; k=1; ok=True; checked=0
for t,v in enumerate(a):
    if k<len(U) and v==U[k-1]+1 and cnt(v,o)==v-1:
        L=U[k-1]+1; Uk=U[k]
        c1 = set(o)==set(range(1,Uk+1))
        c2 = all(cnt(w,o)==U[k-1] for w in range(L,Uk))
        c3 = cnt(Uk,o)==L
        c4 = all(last[w]<t for w in range(U[k-2]+1, U[k-1]+1)) if k>=2 else True
        Um2 = U[k-2] if k>=2 else 12; dm1 = U[k-1]-Um2
        c5 = cnt(Um2,o)==U[k-1] and cnt(U[k-1],o)==Uk and all(cnt(Um2+r,o)==U[k-1]+2**(r.bit_length())-1 for r in range(1,dm1))
        c4 = c4 and c5
        if not (c1 and c2 and c3 and c4):
            ok=False; print("FAIL k",k,"U",Uk,"t",t,c1,c2,c3,c4); break
        checked+=1; k+=1
    o[v]=o.get(v,0)+1
print("N",N,"max",max(a),"epochs checked",checked,"last U checked",U[k-1],"OK" if ok else "")
