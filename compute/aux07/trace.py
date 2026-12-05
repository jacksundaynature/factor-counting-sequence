#!/usr/bin/env python3
"""Trace an orbit of the closed proj_{2,3} system.
usage: trace.py "a,b:o a,b:o ..." pa,pb   (o includes the current visit)"""
import sys
def v(c,p):
    k=0
    while c%p==0: c//=p; k+=1
    return k
def run(o,p,cap=10**6,verbose=True):
    o=dict(o); n=0
    while n<cap:
        c=sum(x for q,x in o.items() if q[0]<=p[0] and q[1]<=p[1])
        q=(v(c,2),v(c,3))
        if verbose: print(f"step {n:3d} at {p} count {c:6d} = {c%6} mod 6 -> {q}")
        if q==(0,0): return n
        o[q]=o.get(q,0)+1; p=q; n+=1
    return n
if __name__=="__main__":
    o={}
    for tok in sys.argv[1].split():
        a,rest=tok.split(','); b,x=rest.split(':'); o[(int(a),int(b))]=int(x)
    p=tuple(int(x) for x in sys.argv[2].split(','))
    print("survival",run(o,p))
