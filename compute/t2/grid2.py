# Lattice word model: letters = integers v in a divisor-closed set V (all >1). Placing v: o_v += 1;
# successor S = 2 + sum_{d|v, d in V} o_d must satisfy gcd(S,P)>1. Explore reachable states (DFS),
# report max o_v per v, and max total. Optional cap on states.
import sys
from math import gcd
import os; BASE=int(os.environ.get("BASE","2")); P=int(sys.argv[1]); V=[int(x) for x in sys.argv[2].split(',')]; cap=int(sys.argv[3]) if len(sys.argv)>3 else 3*10**7
idx={v:i for i,v in enumerate(V)}
divs=[[idx[d] for d in V if v%d==0] for v in V]
start=(0,)*len(V); seen={start}; stack=[start]; best=[0]*len(V); besttot=0
while stack and len(seen)<cap:
    o=stack.pop()
    for i in range(len(V)):
        n=list(o); n[i]+=1
        S=BASE+sum(n[k] for k in divs[i])
        if gcd(S,P)>1:
            t=tuple(n)
            if t not in seen:
                seen.add(t); stack.append(t)
                for c in range(len(V)):
                    if t[c]>best[c]: best[c]=t[c]
                besttot=max(besttot,sum(t))
print("P",P,"V",V,"states",len(seen),"complete" if not stack else "TRUNCATED")
print(" max o:",dict(zip(V,best)),"max total",besttot)
