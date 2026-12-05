import sys
N=int(sys.argv[1]); a=[1]; occ={1:1}
for n in range(N):
    x=a[-1]; s=0
    while x: s+=occ.get(x,0); x>>=1
    a.append(s); occ[s]=occ.get(s,0)+1
# print sequence as rows broken at each new value of the 'odd positions' maybe; show segment
lo,hi=int(sys.argv[2]),int(sys.argv[3])
print(a[lo:hi])
