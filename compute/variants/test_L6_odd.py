"""Class form of L6 in the odd world (S = odd primes, class = odd part, class 1 = powers of 2):
   #{y in (K_T(v), K_N(v)] : Omega(odd(y)) < K} <= P(v) + x(v) + 1,   P(v) includes visits to class 1."""
import sys
N=int(sys.argv[1]); M=N+5
spf=list(range(M+1))
for i in range(2,int(M**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
Om=[0]*(M+1)
for m in range(2,M+1): Om[m]=Om[m//spf[m]]+1
def odd(m):
    while m%2==0: m//=2
    return m
def divs(x):
    ds=[1]
    while x>1:
        p=spf[x]; e=0
        while x%p==0: x//=p; e+=1
        ds=[d*p**k for d in ds for k in range(e+1)]
    return ds
a=[1]; cl=[1]; co={1:1}
for n in range(N):
    y=sum(co.get(d,0) for d in divs(cl[-1])); a.append(y); c=odd(y); cl.append(c); co[c]=co.get(c,0)+1
bad=tests=0
for T,K in [(N//10,2),(N//4,3),(N//2,2)]:
    for v in sorted(set(cl[T+1:N+1]))[:300]:
        dv=set(divs(v)); c=sum(1 for j in range(T+1) if cl[j] in dv); cT=c; P=xv=0
        for t in range(T+1,N+1):
            if cl[t] in dv:
                c+=1
                if cl[t]==v:
                    if t+1<=N and Om[odd(a[t+1])]<K: xv+=1
                else: P+=1
        lhs=sum(1 for y in range(cT+1,c+1) if Om[odd(y)]<K)
        tests+=1; bad+= lhs>P+xv+1
print("odd world L6 class form: tests",tests,"violations",bad)
