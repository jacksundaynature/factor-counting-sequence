# Closed CF-world class dynamics for S={2}: classes a>=1 (2^a), A frozen; count = A + sum_{a'<=a} o[a']; next class v2(count).
import random, sys
def v2(c):
    k=0
    while c%2==0: c//=2; k+=1
    return k
def run(A,o,a,maxs):
    o=o[:]
    for st in range(maxs):
        c=A+sum(o[1:a+1]); a=v2(c)
        if a==0: return st+1
        if a>=len(o): o+= [0]*(a-len(o)+1)
        o[a]+=1
    return maxs
random.seed(int(sys.argv[1])); best=0; bs=None
for it in range(200000):
    A=random.randint(1,64); L=random.randint(1,8)
    o=[0]+[random.randint(0,64) for _ in range(L)]
    a=random.randint(1,L)
    r=run(A,o,a,10000)
    if r>best: best=r; bs=(A,o,a)
print("best survival",best,"state",bs)
