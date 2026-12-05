"""Conjectured closed form for the frozen multiplicities f(v) in the tree world (notes/05 §7.1)."""
import sys
N=int(sys.argv[1]); a=[1]; occ={1:1}
x=1
for n in range(N):
    s=0; y=x
    while y: s+=occ.get(y,0); y>>=1
    x=s; occ[x]=occ.get(x,0)+1
M=max(occ)
def fpred(v):
    if v<=16: return [None,2,1,2,3,4,4,5,6,7,8,8,8,9,10,10,12][v]
    m=v.bit_length()-1          # 2^m <= v < 2^{m+1}
    if v==2**m: return fpred(2**(m-1))+3*2**(m-3)
    r=v-2**m; base=fpred(2**m); half=2**(m-1); cap=2**(m-2)
    h=lambda r: min(1<<(r.bit_length()-1), cap)
    if r<=half: return base+h(r)
    return base+cap+h(r-half)
lim=M//3
bad=[v for v in range(1,lim) if occ.get(v,0)!=fpred(v)]
print("N",N,"max",M,"checked v <",lim,"mismatches",len(bad),bad[:10])
