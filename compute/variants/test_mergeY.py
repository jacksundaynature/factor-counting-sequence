"""merge_Y referee test (notes/05 §14): unconditional rank inequality for every class c=(s,k):
   pi(K_t(c)) - pi(Y) <= Ustrict_t(c) + #{i<=t : class(a(i)) = c, a(i+1) prime > Y}."""
import sys
Y=int(sys.argv[1]); N=int(sys.argv[2]); M=N+5
spf=list(range(M+1))
for i in range(2,int(M**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
def cls(m):
    s=1;k=0
    while m>1:
        p=spf[m]; m//=p
        if p<=Y: s*=p
        else: k+=1
    return (s,k)
le=lambda c,d: d[0]%c[0]==0 and c[1]<=d[1]
a=[1]; C=[cls(1)]; co={C[0]:1}
for n in range(N):
    c=C[-1]; y=sum(v for cc,v in co.items() if le(cc,c)); a.append(y); cy=cls(y); C.append(cy); co[cy]=co.get(cy,0)+1
isp=lambda m: m>Y and spf[m]==m
pis=[0]*(M+1)
for m in range(1,M+1): pis[m]=pis[m-1]+(spf[m]==m and m>=2)
piY=pis[Y]
bad=tests=0
for t in range(200,N,1499):
    for c in set(C[max(0,t-300):t]):
        Kt=sum(1 for j in range(t+1) if le(C[j],c)); own=sum(1 for j in range(t+1) if C[j]==c)
        ownp=sum(1 for i in range(t+1) if C[i]==c and isp(a[i+1]))
        tests+=1; bad+= pis[Kt]-piY > (Kt-own)+ownp
print("Y",Y,"tests",tests,"violations",bad,"bigprime frac",sum(1 for m in a if isp(m))/len(a))
