"""a(j) | 2a(n) world: mechanism of the renewal value 4 and the role of powers of 2."""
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
a=[1]; occ={1:1}; first={1:0}
for n in range(N):
    y=sum(occ.get(d,0) for d in divs(2*a[-1])); a.append(y); occ[y]=occ.get(y,0)+1; first.setdefault(y,n+1)
ispow2=lambda m: m&(m-1)==0
v2=lambda m: (m&-m).bit_length()-1
# 4-producers
prod=Counter(); kinds=Counter()
for n in range(2,N):
    if a[n+1]==4:
        x=a[n]; isfirst = first[x]==n
        kinds[(x%2==1, isfirst)]+=1
print("4 occurrences:",occ.get(4,0),"predecessor (odd?, first occurrence?):",dict(kinds))
# powers of 2: occurrences, last time, successors and predecessors
for i in range(2,20):
    p=2**i
    if p in occ:
        ts=[n for n in range(len(a)) if a[n]==p]
        succ=[a[n+1] for n in ts if n+1<len(a)]
        pred=[a[n-1] for n in ts]
        print(f"2^{i}: occ {occ[p]} first {ts[0]} last {ts[-1]} succ {succ[:6]} pred {pred[:6]}")
# odd values fraction over time and new odd minimal cores
odd_new=sum(1 for v,t in first.items() if v%2==1 and v>1)
print("distinct odd values",odd_new,"distinct values",len(first))
# first appearance of each odd core u>1 that is minimal at that time (no seen value with core d, 1<d<u, d|u)
def odd(m):
    while m%2==0: m//=2
    return m
seen_cores=set(); stat=Counter(); outs=Counter()
for n in range(2,N):
    x=a[n]; u=odd(x)
    if u>1 and u not in seen_cores:
        minimal = not any((d in seen_cores) for d in divs(u) if 1<d<u)
        if minimal:
            av=v2(x); stat[av]+=1; outs[(av,a[n+1])]+=1
        seen_cores.add(u)
    elif u>1: seen_cores.add(u)
print("new minimal cores by 2-adic exponent a of first appearance:",dict(sorted(stat.items())))
print("most common (a, output):",outs.most_common(12))
# total powers-of-2 occurrences vs occ(4)
print("total occ of powers of 2 >= 4:",sum(c for v,c in occ.items() if v>=4 and ispow2(v)),"occ(4):",occ[4])
