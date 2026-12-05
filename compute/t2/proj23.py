# proj_S sequence for S={2,3}: F(n+1) = #{j<=n : g(F(j)) | g(F(n))}, g = 3-smooth part. Track gaps between class-1 terms.
import sys
from collections import defaultdict
def g(x):
    a=b=0
    while x%2==0: x//=2; a+=1
    while x%3==0: x//=3; b+=1
    return a,b
N=int(sys.argv[1])
o=defaultdict(int); x=1; o[(0,0)]=1; last=0; gaps=[]; maxgap=0
for n in range(N):
    a,b=g(x)
    c=sum(o[(i,j)] for i in range(a+1) for j in range(b+1))
    x=c; s=g(x); o[s]+=1
    if s==(0,0):
        gap=n+1-last; last=n+1; gaps.append(gap); maxgap=max(maxgap,gap)
    if (n+1) in (10**3,10**4,10**5,10**6):
        print(n+1,"class-1 terms",o[(0,0)],"max gap",maxgap,"mean gap",(n+1)/o[(0,0)],"classes used",len(o),"max class",max(2**i*3**j for i,j in o))
