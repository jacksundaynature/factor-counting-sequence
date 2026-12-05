N=200000; a=[1]; occ={1:1}; M=1
def cnt(y):
    s=0
    while y: s+=occ.get(y,0); y>>=1
    return s
marks={}
for n in range(N):
    s=cnt(a[-1]); a.append(s); occ[s]=occ.get(s,0)+1
    if s>M:
        M=s
        if M in (16,24,32,48,64,96,128):
            marks[M]=(n+1,{v:occ.get(v,0) for v in range(1,M+1)},{v:cnt(v) for v in range(1,M+1)})
for M,(t,o,c) in sorted(marks.items()):
    print("M=%d first at t=%d"%(M,t))
    print("  occ:",[o[v] for v in range(1,M+1)])
    print("  cnt:",[c[v] for v in range(1,M+1)])
