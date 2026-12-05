"""Referee tests for notes/06 §6.4 (rank-lemma transplants), unconditional forms.
(b) Omega-world: pi(S_k(t)) <= S_{k-1}(t) + #{i <= t : Omega(a(i)) = k, a(i+1) prime}.
(a) squarefree world (index form): for P and every v, t:
    #{j in [1, D_t(v)] : j >= 2, gcd(e(j), P) = 1} <= #{i <= t : e(a(i)) proper divisor of e(v)} + #{i <= t : a(i) = v, a(i+1) in F_P}."""
import math
N=40000; M=4*N+10
spf=list(range(M+1))
for i in range(2,int(M**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
Om=[0]*(M+1)
for m in range(2,M+1): Om[m]=Om[m//spf[m]]+1
isprime=lambda m: m>=2 and spf[m]==m
# (b)
a=[1]; cnt=[0]*64; cnt[0]=1
for n in range(N):
    y=sum(cnt[:Om[a[-1]]+1]); a.append(y); cnt[Om[y]]+=1
bad=tests=0
for t in range(100,N,997):
    S=[sum(1 for j in range(t+1) if Om[a[j]]<=k) for k in range(8)]
    for k in range(1,8):
        own=sum(1 for i in range(t+1) if Om[a[i]]==k and isprime(a[i+1]))
        pi=sum(1 for r in range(2,S[k]+1) if isprime(r))
        tests+=1; bad+= pi> S[k-1]+own
print("(b) Omega-world rank inequality: tests",tests,"violations",bad)
# (a)
sqf=[0]
for x in range(1,M):
    y=x; ok=True
    while y>1:
        p=spf[y]; y//=p
        if y%p==0: ok=False; break
    if ok: sqf.append(x)
    if len(sqf)>N+5: break
inv={s:i for i,s in enumerate(sqf)}
def divs(x):
    ds=[1]
    while x>1:
        p=spf[x]; x//=p; ds=ds+[d*p for d in ds]
    return ds
a=[1]; occ={1:1}
for n in range(N):
    e=sqf[a[-1]]; y=sum(occ.get(inv[d],0) for d in divs(e)); a.append(y); occ[y]=occ.get(y,0)+1
bad=tests=0
for P in (6,30,210):
    for t in range(1000,N,4999):
        for v in set(a[t-200:t]):
            ev=sqf[v]; dv=set(divs(ev)); D=sum(1 for j in range(t+1) if sqf[a[j]] in dv)
            Fc=sum(1 for j in range(2,D+1) if math.gcd(sqf[j],P)==1)
            prop=sum(1 for j in range(t+1) if sqf[a[j]] in dv and a[j]!=v)
            own=sum(1 for i in range(t+1) if a[i]==v and math.gcd(sqf[a[i+1]],P)==1 and a[i+1]>=2)
            tests+=1; bad+= Fc> prop+own
print("(a) squarefree rank inequality: tests",tests,"violations",bad)
