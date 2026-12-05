import numpy as np, sys
N=int(float(sys.argv[1])); fn=sys.argv[2]
F=np.fromfile(fn,dtype=np.uint32)[:N+1]
m=np.bincount(F).astype(np.int64)
V=len(m)
# maxdiv[v] = max over proper divisors e>1 of v of m[e]; mindiv similarly over divisors that are values
maxd=np.zeros(V,np.int64); 
for e in range(2,V//2+1):
    if m[e]==0: continue
    sl=maxd[2*e::e]; np.maximum(sl,m[e],out=sl)
vals=np.nonzero(m)[0]; vals=vals[vals>=2]
comp=vals[maxd[vals]>0]
r=m[comp]/maxd[comp]
print("N",N,"values",len(vals),"nonminimal",len(comp))
print("violations m(v)>maxdiv:",int((r>1).sum()),"max ratio",r.max(),"at v=",comp[r.argmax()],"m=",m[comp[r.argmax()]],"maxd=",maxd[comp[r.argmax()]])
bad=comp[r>1]
print("first violations:",[(int(v),int(m[v]),int(maxd[v])) for v in bad[:30]])
print("ratio>=2:",[(int(v),int(m[v]),int(maxd[v])) for v in comp[r>=2][:30]])
# minimal values (no proper divisor value)
mins=vals[maxd[vals]==0]
print("minimal values count",len(mins),"max mult among minimal",m[mins].max(), "top", sorted([(int(m[x]),int(x)) for x in mins])[-10:])
