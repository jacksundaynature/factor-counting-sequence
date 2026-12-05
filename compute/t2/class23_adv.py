import random, copy, sys
def v(c,p):
    k=0
    while c%p==0: c//=p; k+=1
    return k
def run(o,a,b,maxsteps):
    o=[row[:] for row in o]
    for step in range(maxsteps):
        c=sum(o[i][j] for i in range(a+1) for j in range(b+1))
        a,b=v(c,2),v(c,3)
        if a==0 and b==0: return step+1
        if a>=len(o) or b>=len(o): return maxsteps
        o[a][b]+=1
    return maxsteps
random.seed(int(sys.argv[1])); K=30; best=0
cur=[[0]*K for _ in range(K)]; cur[0][0]=5; st=(1,0)
for it in range(20000):
    o=[row[:] for row in cur]
    for _ in range(random.randint(1,3)):
        i=random.randint(0,6); j=random.randint(0,4)
        o[i][j]=max(0,o[i][j]+random.randint(-20,20)) if (i,j)!=(0,0) else max(1,o[i][j]+random.randint(-5,5))
    a,b=random.choice([st,(random.randint(0,4),random.randint(0,3))])
    if (a,b)==(0,0): continue
    r=run(o,a,b,100000)
    if r>=best: best=r; cur=o; st=(a,b)
print("best survival steps found:",best)
