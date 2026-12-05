import sys
N=int(sys.argv[1]); a=[1]; occ={1:1}
for n in range(N):
    x=a[-1]; s=0
    while x: s+=occ.get(x,0); x>>=1
    a.append(s); occ[s]=occ.get(s,0)+1
# compress: group consecutive pairs (a[i],a[i+1]) where a[i] constant: "u: w-range"
i=int(sys.argv[2]); end=int(sys.argv[3]); out=[]
while i<end:
    u=a[i]; ws=[]
    j=i
    while j+1<end and a[j]==u: ws.append(a[j+1]); j+=2
    if len(ws)>=2: out.append(f"[{i}] {u}|{ws[0]}..{ws[-1]}({len(ws)})"); i=j
    else: out.append(f"[{i}] {a[i]}"); i+=1
print("\n".join(out))
