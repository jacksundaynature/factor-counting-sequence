import sys
from collections import Counter
def run(k,N):
    a=[1]*k; occ=Counter({1:k})
    def divs(x):
        ds=[]; i=1
        while i*i<=x:
            if x%i==0: ds.append(i); 
            if x%i==0 and i*i!=x: ds.append(x//i)
            i+=1
        return ds
    while len(a)<N:
        x=a[-1]; y=sum(occ[d] for d in divs(x)); a.append(y); occ[y]+=1
    return a
k=int(sys.argv[1]); N=int(sys.argv[2])
a=run(k,N)
first=next(i for i,v in enumerate(a) if v>2*k)
print("k",k,"first >2k at n=",first,"value",a[first],"k^2+k+1=",k*k+k+1)
print(a[:min(len(a),first+40)][-60:])
