import sys
N=int(sys.argv[1]); a=[1]; occ={1:1}
for n in range(N):
    x=a[-1]; s=0
    while x: s+=occ.get(x,0); x>>=1
    a.append(s); occ[s]=occ.get(s,0)+1
print(a[:200])
# record times when max increases
mx=0
for i,v in enumerate(a):
    if v>mx: mx=v; 
    if v==mx and (v&(v-1))==0: print("first", v, "at", i)
print(sorted(occ.items())[:70])
