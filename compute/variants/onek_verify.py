"""Verify Theorem O (notes/05 §9): exact sequence for the seed 1^k up to time k^2+3k+3."""
exec(open('onek.py').read().split('k=int(sys.argv[1])')[0])
def predicted(k):
    a=[1]*k+[k]
    for u in range(k+1,2*k+1):
        a.append(u)
        for i in range(1,2*k-u+1): a+= [u,u+i]
    e=len(a); assert e==k*k+k+1
    a.append(2*k+1)
    for i in range(1,k+1):
        a.append(k+i)
        if i<k: a.append(2*k+1)
    a+= [2*k+2,2*k+2,2*k+3]
    return a
bad=[]
for k in range(3,121):
    p=predicted(k); r=run(k,len(p))
    if p!=r[:len(p)]: bad.append(k)
print("checked k=3..120, mismatches:",bad)
