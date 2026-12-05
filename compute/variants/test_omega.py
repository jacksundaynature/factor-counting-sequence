"""Omega-world a(n+1) = #{j<=n : Omega(a(j)) <= Omega(a(n))}: check the unconditional sweep inequality of notes/05
Prop 3.10:  #{m in (K_T(k), K_T(k)+V] : Omega(m) < X} <= #{n>T : Omega(a(n)) < k} + #{n>T : Omega(a(n))=k, Omega(a(n+1)) < X}
where V = #{n > T : Omega(a(n)) <= k}."""
import sys
N=int(sys.argv[1]); M=N+3
Om=[0]*(M+1); spf=list(range(M+1))
for i in range(2,int(M**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
for m in range(2,M+1): Om[m]=Om[m//spf[m]]+1
cnt=[0]*64; cnt[0]=1; a=[1]; cl=[0]
for n in range(N):
    k=cl[-1]; y=sum(cnt[:k+1]); a.append(y); c=Om[y]; cl.append(c); cnt[c]+=1
bad=tests=0
for T in [10,100,1000,N//10,N//2]:
    for X in [1,2,3,4,5]:
        for k in range(X,12):
            KT=sum(1 for j in range(T+1) if cl[j]<=k)
            V=sum(1 for n in range(T+1,N) if cl[n]<=k)
            A=sum(1 for m in range(KT+1,KT+V+1) if Om[m]<X)
            B=sum(1 for n in range(T+1,N) if cl[n]<k)+sum(1 for n in range(T+1,N) if cl[n]==k and Om[a[n+1]]<X)
            tests+=1; bad+= A>B
print("tests",tests,"violations",bad, "class1 frac", sum(1 for c in cl if c==1)/len(cl))
