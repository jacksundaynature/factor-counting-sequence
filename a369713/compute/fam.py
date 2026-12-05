import sys,time
from mu_ind import moebius, ordcount
for arg in sys.argv[1:]:
    sh=tuple(int(a) for a in arg.split(','))
    t=time.time(); F,mu=moebius(sh)
    S=sum(abs(m) for m in mu); signed=sum((-1)**(len(f)+1)*m for f,m in zip(F,mu)); H=sum(ordcount(f) for f in F)
    v=sum(1 for f,m in zip(F,mu) if (-1)**(len(f)+1)*m<0)
    Lv=sum(1 for f,m in zip(F,mu) if abs(m)>ordcount(f))
    r=max(abs(m)/ordcount(f) for f,m in zip(F,mu) if len(f)>1)
    bot=[m for f,m in zip(F,mu) if len(f)==sum(sh)]
    print(arg,"#P",len(F),"S",S,"signed",signed,"H",H,"S/H %.4f"%(S/H),"H1viol",v,"Lviol",Lv,"maxratio %.3f"%r,"mu(bottom)",bot[0] if bot else None,"%.0fs"%(time.time()-t),flush=True)
