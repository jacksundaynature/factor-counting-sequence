import sys
N=int(sys.argv[1]); a=[1]; occ={1:1}; mx=1
def cnt(y):
    s=0
    while y: s+=occ.get(y,0); y>>=1
    return s
viol=0; maxslack=-10**9
for n in range(N):
    x=a[-1]; s=cnt(x)
    a.append(s); occ[s]=occ.get(s,0)+1
    if s>mx: mx=s
    if n%997==0 or n<2000:
        # max over values y of cnt(y) - mx
        m=max(cnt(y)-mx for y in occ)
        if m>1: viol+=1
        maxslack=max(maxslack,m)
print("N",N,"checked; max over values of count(y)-M:",maxslack,"violations of <=1:",viol)
# Which values attain count = M+1 at the end?
print("values with count >= M:",[(y,cnt(y)) for y in sorted(occ) if cnt(y)>=mx][:20], "M=",mx)
