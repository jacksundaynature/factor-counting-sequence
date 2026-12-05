#!/usr/bin/env python3
"""Numerical checks of the lemmas in notes/07_proj23.md on surviving orbit segments of the closed
proj_{2,3} system (random states, hill-climbed states, and the distinct-path constructions).
For an orbit p_0 (initial, already counted in o_0), p_1..p_N (all != (0,0)):
 (R)  run lemma:    h(t) <= 3(Pi(t)+1)+1                          for every class t
 (I)  interval lemma: #{y in (x,x+L]: ht(g(y)) >= H} <= eps_H L + H + 1
 (E)  h(s) <= eps_H U(s) + (H+1) + e_H(s)        for every s, H=1..10
 (S)  s_{j+1} <= M + U(s_j)   (j>=1),  s_1 <= M
 (W)  Phi_theta <= bound from bound.py formula, N <= Phi X^theta (theta=1/2, H=5)."""
import random, math, sys
from bound import L, eps, zeta
from construct import build
def v(c,p):
    k=0
    while c%p==0: c//=p; k+=1
    return k
def orbit(o,p,cap=100000):
    o=dict(o); path=[p]; counts=[]
    while len(path)<=cap:
        c=sum(x for q,x in o.items() if q[0]<=p[0] and q[1]<=p[1])
        counts.append(c)
        q=(v(c,2),v(c,3))
        if q==(0,0): break
        o[q]=o.get(q,0)+1; p=q; path.append(p)
    return path,counts
def le(q,p): return q[0]<=p[0] and q[1]<=p[1]
def ht(p): return p[0]+p[1]
viol={'R':0,'E':0,'S':0,'W':0,'I':0}; tests={'R':0,'E':0,'S':0,'W':0,'I':0}
def check(o,p0):
    M=sum(o.values())
    path,counts=orbit(o,p0)
    N=len(path)-1
    vis=path[1:]
    cls=set(vis)
    h={s:vis.count(s) for s in cls}
    U={s:sum(1 for q in vis if le(q,s)) for s in cls}
    Pi={s:U[s]-h[s] for s in cls}
    for t in cls:
        tests['R']+=1
        if h[t]>3*(Pi[t]+1)+1: viol['R']+=1
    for H in range(1,11):
        e={s:0 for s in cls}
        for j in range(1,N+1):
            if j==N or ht(path[j+1])<H: e[path[j]]+=1
        for s in cls:
            tests['E']+=1
            if h[s]>eps(H)*U[s]+H+1+e[s]+1e-9: viol['E']+=1
    for j in range(N):
        s_next=2**path[j+1][0]*3**path[j+1][1]
        tests['S']+=1
        bound=M if j==0 else M+U[path[j]]
        if s_next>bound: viol['S']+=1
    th,H=0.5,5; z=zeta(th); ee=eps(H)
    Phi_b=((H+1)*(z-1)+(L(H)+1)*2**-th)/(1-ee*z)
    Phi=sum(h[s]*(2**s[0]*3**s[1])**-th for s in cls)
    tests['W']+=1
    if Phi>Phi_b: viol['W']+=1
    return N,M
def interval_test(trials=20000):
    for _ in range(trials):
        x=random.randint(0,10**6); Ln=random.randint(1,5000); H=random.randint(1,12)
        cnt=0
        for y in range(x+1,x+Ln+1):
            if v(y,2)+v(y,3)>=H: cnt+=1
        tests['I']+=1
        if cnt>eps(H)*Ln+H+1+1e-9: viol['I']+=1
if __name__=="__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
    interval_test(3000)
    best=0
    for trial in range(3000):
        o={(0,0):random.randint(0,60)}
        for _ in range(random.randint(1,25)):
            q=(random.randint(0,7),random.randint(0,5))
            o[q]=o.get(q,0)+random.randint(1,300)
        p=random.choice([q for q in o if q!=(0,0)] or [(1,0)])
        o[p]=o.get(p,0)+1
        N,M=check(o,p); best=max(best,N)
    for X in [10**3,10**6,10**9]:
        cl=[(a,b) for a in range(40) for b in range(30) if (a,b)!=(0,0) and 2**a*3**b<=X]
        for _ in range(3):
            random.shuffle(cl); o=build(cl); check(o,cl[0])
    print("tests",tests); print("violations",viol); print("max random survival",best)
