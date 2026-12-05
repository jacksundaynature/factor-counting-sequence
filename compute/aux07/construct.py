#!/usr/bin/env python3
"""Lower-bound construction (notes/07_proj23.md, Prop. L): any finite sequence of DISTINCT classes
p_0, p_1, ..., p_N (none equal to (0,0)) is the orbit of some finite-support state of mass
M <= sum_j 6*2^{a_{j+1}}3^{b_{j+1}} (+ small).
Build the state, run the closed system, check that it follows the prescribed path."""
import random, sys, math
from trace import run, v
def build(path):
    N=len(path)-1
    # D_j = #{1<=i<=j : p_i <= p_j}
    D=[sum(1 for i in range(1,j+1) if path[i][0]<=path[j][0] and path[i][1]<=path[j][1]) for j in range(N+1)]
    target={}
    for j in range(N):
        a,b=path[j+1]; m=2**(a+1)*3**(b+1); target[j]=(2**a*3**b % m, m)
    order=sorted(range(N+1),key=lambda j:path[j][0]+path[j][1])
    o={}
    for j in order:
        p=path[j]
        low=sum(x for q,x in o.items() if q[0]<=p[0] and q[1]<=p[1] and q!=p)
        if j<N:
            r,m=target[j]
            x=(r-D[j]-low)%m
        else: x=0
        if j==0 and x==0: x=target[0][1] if N>0 else 1
        o[p]=x
    return o
def check(path):
    o=build(path)
    M=sum(o.values())
    # replay and verify path
    oo=dict(o); p=path[0]; ok=True
    for j in range(len(path)-1):
        c=sum(x for q,x in oo.items() if q[0]<=p[0] and q[1]<=p[1])
        q=(v(c,2),v(c,3))
        if q!=path[j+1]: ok=False; break
        oo[q]=oo.get(q,0)+1; p=q
    surv=run(o,path[0],cap=10**5,verbose=False)
    return ok,M,surv
if __name__=="__main__":
    random.seed(1)
    for X in [10**2,10**4,10**6,10**9,10**12,10**18,10**30]:
        cl=[(a,b) for a in range(120) for b in range(80) if (a,b)!=(0,0) and 2**a*3**b<=X]
        for trial in range(2):
            path=cl[:]; random.shuffle(path)
            ok,M,surv=check(path)
            lm=math.log(M)
            print(f"X={X:.0e} path {len(path)} followed={ok} mass M={M:.3e} survival={surv}  surv/(ln M)^2={surv/lm**2:.3f}")
