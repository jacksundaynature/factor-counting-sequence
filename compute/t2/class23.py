# Forced class dynamics of proj_S for S={2,3} in the CF world (class 1 frozen):
# state o[a][b] = occurrences of class 2^a 3^b (o[0][0]=A, frozen); current class (a,b);
# count c = sum_{a'<=a,b'<=b} o[a'][b']; next class = (v2(c), v3(c)); hitting class (0,0) = a term coprime to 6.
import random, sys
def v(c,p):
    k=0
    while c%p==0: c//=p; k+=1
    return k
def run(o,a,b,maxsteps):
    for step in range(maxsteps):
        c=sum(o[i][j] for i in range(a+1) for j in range(b+1))
        a,b=v(c,2),v(c,3)
        if a==0 and b==0: return step+1
        o[a][b]+=1
    return None
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
K=40; res=[]
for trial in range(300):
    o=[[0]*K for _ in range(K)]
    o[0][0]=random.randint(1,50)
    for _ in range(random.randint(0,30)):
        i=random.randint(0,5); j=random.randint(0,4)
        if (i,j)!=(0,0): o[i][j]+=random.randint(1,200)
    a,b=random.randint(0,4),random.randint(0,3)
    if (a,b)==(0,0): a=1
    r=run(o,a,b,20000)
    res.append(r)
hit=[r for r in res if r is not None]
print("trials",len(res),"hit class 1:",len(hit),"never(20000 steps):",len(res)-len(hit))
print("steps to hit: max",max(hit),"mean",sum(hit)/len(hit))
