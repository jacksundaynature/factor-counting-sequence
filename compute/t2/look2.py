import numpy as np, sys
from collections import defaultdict, Counter
N=int(sys.argv[1])
F=np.fromfile('../data/f10000000.bin',dtype=np.uint32)[:N+1].astype(np.int64)
succ=defaultdict(list)
for n in range(N): succ[int(F[n])].append(int(F[n+1]))
mult=Counter(F.tolist())
top=mult.most_common(25)
print("top multiplicities:",top)
for v in [3,4,6,12,24,36,60,120,360,720,7452,3312]:
    s=succ[v]; g=np.diff(s) if len(s)>1 else []
    print(v,"m=",len(s),"first succ",s[:12],"gaps mean",np.mean(g) if len(g) else None,"frac gap1",np.mean(np.array(g)==1) if len(g) else None, "last",s[-3:])
# where is each value's multiplicity vs value
for lo,hi in [(3,10),(10,100),(100,1000),(1000,10000),(10000,100000)]:
    ms=[mult[v] for v in range(lo,hi) if mult[v]>0]
    print(lo,hi,"present",len(ms),"of",hi-lo,"mean mult",np.mean(ms) if ms else 0, "max",max(ms) if ms else 0)
