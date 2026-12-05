"""L6 of notes/04 §28 (window counter-visit inequality) in other worlds, index form:
   #{y in (c_T(v), c_N(v)] : Omega(e(y)) < K} <= P(v) + x(v),
   P(v) = visits in (T,N] to strict down-set elements of v, x(v) = own visits in (T,N] whose successor has Omega(e(.)) < K.
Worlds: depth-1 (ball {y} u {y/p}), squarefree enumeration, a(j) | 2a(n), tree (heap ancestors, 'Omega' := Omega of index)."""
import sys
N=int(sys.argv[1]); M=4*N+10
spf=list(range(M+1))
for i in range(2,int(M**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
Om=[0]*(M+1)
for m in range(2,M+1): Om[m]=Om[m//spf[m]]+1
def divisors(x):
    ds=[1]
    while x>1:
        p=spf[x]; e=0
        while x%p==0: x//=p; e+=1
        ds=[d*p**k for d in ds for k in range(e+1)]
    return ds
sqf=[0]; sinv={}
for x in range(1,M):
    ok=True; y=x
    while y>1:
        p=spf[y]; y//=p
        if y%p==0: ok=False; break
    if ok: sqf.append(x); sinv[x]=len(sqf)-1
worlds={
 'depth1': (lambda c: [c]+[c//p for p in set(divisors(c)) if p>1 and spf[p]==p], lambda c:c),
 'sqf':    (lambda c: [sinv[d] for d in divisors(sqf[c])], lambda c:sqf[c]),
 'div2':   (lambda c: [d for d in divisors(2*c) if d<=N+2], lambda c:c),
 'tree':   (lambda c: [c>>k for k in range(c.bit_length())], lambda c:c),
}
for name,(down,elem) in worlds.items():
    a=[1]; occ={1:1}
    for n in range(N):
        y=sum(occ.get(u,0) for u in down(a[-1])); a.append(y); occ[y]=occ.get(y,0)+1
    bad=tests=0
    for (T,K) in [(N//10,2),(N//5,3),(N//2,4)]:
        vals=set(a[T+1:N+1])
        for v in list(vals)[:400]:
            dv=set(down(v)); strict=dv-{v}
            cT=sum(1 for t in range(T+1) if v in set(down(a[t])) ) if False else None
            # counter of v at time t = #{j<=t : a(j) in down(v)}
            c=sum(1 for j in range(T+1) if a[j] in dv); cT=c
            P=xv=0
            for t in range(T+1,N+1):
                if a[t] in dv:
                    c+=1
                    if a[t]==v:
                        if Om[elem(a[t+1])] < K if t+1<=N else False: xv+=1
                    else: P+=1
            if N+1>len(a)-1: pass
            lhs=sum(1 for y in range(cT+1,c+1) if Om[elem(y)]<K)
            # the output at t=N (a[N+1]) is outside the stored prefix: allow +1
            tests+=1; bad+= lhs> P+xv+1
    print(name,"tests",tests,"violations",bad)
