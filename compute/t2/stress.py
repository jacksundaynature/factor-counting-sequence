import random, math
# (i) Weighted-sum lemma: if h(v) <= kappa*sum_{e|v,1<e<v} h(e) + a(v) on [2,W] (h,a>=0), then
#     S := sum h(v)/v <= sum a(v)/v / (1 - kappa*log W)   when kappa*log W < 1.
def test_ws(trials=3000):
    bad=0
    for _ in range(trials):
        W=random.randint(2,400); kappa=random.random()/ (math.log(W)+1e-9) * random.random()
        a=[0,0]+[random.random()*random.choice([0,1,10]) for _ in range(2,W+1)]
        h=[0]*(W+1)
        for v in range(2,W+1):
            P=sum(h[e] for e in range(2,v) if v%e==0)
            h[v]=(kappa*P+a[v])*random.random()**0.2   # anything <= bound (often near equality)
        S=sum(h[v]/v for v in range(2,W+1)); A=sum(a[v]/v for v in range(2,W+1))
        if kappa*math.log(W)<1 and S>A/(1-kappa*math.log(W))+1e-9: bad+=1
    return bad
# (ii) divisor trick: every m with Omega(m)>=K has a divisor d with Omega(d)=j, d<=m^{j/K} (j<=K)
def omega_list(m):
    f=[];p=2
    while p*p<=m:
        while m%p==0: f.append(p); m//=p
        p+=1
    if m>1: f.append(m)
    return f
def test_div(trials=200000):
    bad=0
    for _ in range(trials):
        m=random.randint(2,10**9); f=omega_list(m); W=len(f)
        K=random.randint(1,W); j=random.randint(1,K)
        d=math.prod(sorted(f)[:j])
        if not (m%d==0 and d<=m**(j/K)*(1+1e-12)): bad+=1
    return bad
# (ii') counting: #{m in I: Omega(m)>=K} <= sum_{d<=D, Omega(d)=j} (L/d+1), D=max(I)^{j/K}
def test_count(trials=300):
    bad=0
    for _ in range(trials):
        x=random.randint(10**3,10**6); L=random.randint(1,3000); K=random.randint(2,8); j=random.randint(1,K)
        I=range(x,x+L); D=int((x+L)**(j/K))+1
        lhs=sum(1 for m in I if len(omega_list(m))>=K)
        rhs=sum(L/d+1 for d in range(2,D+1) if len(omega_list(d))==j)
        if lhs>rhs+1e-9: bad+=1
    return bad
random.seed(7)
print("weighted-sum lemma violations:",test_ws())
print("divisor-trick violations:",test_div())
print("interval-count violations:",test_count())
