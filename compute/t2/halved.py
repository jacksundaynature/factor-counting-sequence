# Fake world: G(n+1) = floor((c_n(G(n)) + off)/2), c_n = #{j<=n : G(j) | G(n)}.
import sys
from collections import Counter
N=int(sys.argv[1]); off=int(sys.argv[2])
def divs(n):
    r=[];i=1
    while i*i<=n:
        if n%i==0:
            r.append(i)
            if i*i!=n: r.append(n//i)
        i+=1
    return r
G=[1]; occ=Counter({1:1})
for n in range(N):
    c=sum(occ[d] for d in divs(G[-1]))
    g=max(1,(c+off)//2); G.append(g); occ[g]+=1
print("off",off,"first 40",G[:40])
print("max",max(G),"distinct",len(occ),"most common",occ.most_common(8))
print("last 20",G[-20:])
