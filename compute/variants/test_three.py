"""notes/05 §12: the predecessor x_m of the m-th 3 is a first occurrence, and (for m >= 2) every prime factor of x_m
exceeds m. Also checks the general template: if F(n+1)=v and all of [2,z] occurred before n, then x=F(n) has < v-2
divisors in [2,z] (x > z)."""
import sys
N=int(sys.argv[1]); M=N+5
spf=list(range(M+1))
for i in range(2,int(M**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
def divs(x):
    ds=[1]
    while x>1:
        p=spf[x]; e=0
        while x%p==0: x//=p; e+=1
        ds=[d*p**k for d in ds for k in range(e+1)]
    return ds
F=[1]; occ={1:1}
for n in range(N):
    y=sum(occ.get(d,0) for d in divs(F[-1])); F.append(y); occ[y]=occ.get(y,0)+1
t=[i for i in range(len(F)) if F[i]==3]
bad=0; seen=set()
first={}
for i,v in enumerate(F): first.setdefault(v,i)
for m,tm in enumerate(t,1):
    x=F[tm-1]
    if first[x]!=tm-1: bad+=1
    if m>=2 and spf[x]<=m: bad+=1
print("occ3",len(t),"violations (first-occurrence / roughness):",bad)
# template check for v=4,5,6
seenby={}  # time when all of [2,z] occurred
need=set(); 
for v in (4,5,6,10):
    badv=0; cnt=0
    for z in (10,30,100):
        nz=max(first.get(d,10**18) for d in range(2,z+1))
        for n in range(nz+1,len(F)-1):
            if F[n+1]==v and F[n]>z:
                cnt+=1
                k=sum(1 for d in divs(F[n]) if 2<=d<=z)
                if k>=v-2: badv+=1
    print("v",v,"template instances",cnt,"violations",badv)
# D3': composite predecessors x_m satisfy x_m >= (m+1)^2; occ_N(3) <= pi(N+1) + sqrt(N) + 1
import math
comp=[(m,F[tm-1]) for m,tm in enumerate(t,1) if spf[F[tm-1]]!=F[tm-1]]
print("composite predecessors:",len(comp),"violations of x_m >= (m+1)^2:",sum(1 for m,x in comp if x<(m+1)**2), comp[:8])
pi=sum(1 for q in range(2,N+2) if spf[q]==q)
print("occ3",len(t),"<= pi(N+1)+sqrt(N)+1 =",pi+int(math.isqrt(N))+1)
