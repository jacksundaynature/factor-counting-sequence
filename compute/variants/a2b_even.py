import sys
from collections import Counter
N=int(sys.argv[1]); M=2*N+10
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
def odd(m):
    while m%2==0: m//=2
    return m
a=[1]; occ={1:1}
for n in range(N):
    y=sum(occ.get(d,0) for d in divs(2*a[-1])); a.append(y); occ[y]=occ.get(y,0)+1
seen=set(); ev0=0; ev=[]
occ4=0
for n in range(2,N):
    x=a[n]; u=odd(x)
    if x==4: occ4+=1
    if u>1 and u not in seen:
        if not any(d in seen for d in divs(u) if 1<d<u):
            av=(x&-x).bit_length()-1
            if av==0: ev0+=1
            else: ev.append((n,x,av,a[n+1],occ4))
    if u>1: seen.add(u)
print("N",N,"a=0 events",ev0,"a>=1 events",len(ev))
for e in ev[:20]:
    n,x,av,y,o4=e
    later=sum(1 for m in range(n+2,len(a)) if a[m]==y)
    print(f" t={n} x={x}=2^{av}*{x>>av} out={y} occ4_at_t={o4} out-4-occ4={y-4-o4} later occurrences of out={later}")
