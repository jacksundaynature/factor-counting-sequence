import sys
N=int(sys.argv[1]); a=[1]; occ={1:1}; mx=1; bad=0; jumps=[]
for n in range(N):
    x=a[-1]; s=0
    while x: s+=occ.get(x,0); x>>=1
    if s>mx:
        if s!=mx+1: bad+=1; jumps.append((n+1,mx,s))
        mx=s
    a.append(s); occ[s]=occ.get(s,0)+1
print("N",N,"max",mx,"new-max jumps != +1:",bad,jumps[:10])
