import sys
from collections import Counter
N=int(sys.argv[1])
F=[1]; cnt=Counter({1:1})
def divs(n):
    r=[];i=1
    while i*i<=n:
        if n%i==0:
            r.append(i)
            if i*i!=n: r.append(n//i)
        i+=1
    return r
for n in range(N):
    v=F[-1]
    c=sum(cnt[d] for d in divs(v))
    F.append(c); cnt[c]+=1
print(F[:60])
print("max",max(F),"distinct",len(cnt))
print("most common",cnt.most_common(15))
mx=0
for i,x in enumerate(F):
    if x>mx and (i<100 or x%50==0 or True):
        mx=x
print("count of 3",cnt[3])
import math
for M in [10**3,10**4,10**5,len(F)-1]:
    if M<len(F): print(M, max(F[:M+1]), sum(F[:M+1])/(M+1))
