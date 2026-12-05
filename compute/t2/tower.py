# Tower word model: letters 1..A (values p^1..p^A). Placing letter a: o_a+=1, successor S=2+sum_{c<=a} o_c
# must satisfy gcd(S,P)>1 (CF constraint). Explore reachable states; report max o_a.
import sys
from math import gcd
P=int(sys.argv[1]); A=int(sys.argv[2])
start=(0,)*A
seen={start}; stack=[start]; best=[0]*A
while stack:
    o=stack.pop()
    for a in range(A):
        n=list(o); n[a]+=1
        S=2+sum(n[:a+1])
        if gcd(S,P)>1:
            t=tuple(n)
            if t not in seen:
                seen.add(t); stack.append(t)
                for c in range(A): best[c]=max(best[c],t[c])
print("P",P,"A",A,"states",len(seen),"max o_a",best)
