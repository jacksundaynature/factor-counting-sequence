N=6000; a=[1]; occ={1:1}; M=1
def cnt(y):
    s=0
    while y: s+=occ.get(y,0); y>>=1
    return s
for n in range(N):
    x=a[-1]; s=cnt(x); a.append(s); occ[s]=occ.get(s,0)+1; M=max(M,s)
    if n in (300,301,302,303,1000,1001,1002,2500,4000):
        top=[(y,cnt(y)-M) for y in sorted(occ) if cnt(y)>=M-1]
        print(n+1,"M",M,"cur",s,"top(y, count-M):",top[:30])
