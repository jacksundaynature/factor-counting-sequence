"""Referee test for 04 §31.7-31.8 (Theorems H', H''), unconditional form of step (i):
for every t >= 2, let w = the divisibility-minimal value >= 2 among F(0..t) dividing F(t); then the first
occurrence t_w of w is followed by 3 (F(t_w + 1) = 3), and t_w <= t."""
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
F=[1]; occ={1:1}; first={1:0}
for n in range(N):
    y=sum(occ.get(d,0) for d in divs(F[-1])); F.append(y); occ[y]=occ.get(y,0)+1; first.setdefault(y,n+1)
bad=0; tests=0
seen_first=first
for t in range(2,N,7):
    x=F[t]
    cands=[d for d in divs(x) if d>=2 and d in first and first[d]<=t]
    mins=[d for d in cands if not any(e!=d and d%e==0 for e in cands)]
    for w in mins:
        tests+=1
        if not (first[w]+1<=N and F[first[w]+1]==3): bad+=1
print("tests",tests,"violations",bad)
