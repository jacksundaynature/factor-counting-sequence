"""multprof.py -- (1) argmax / top-20 multiplicities and (2) monotonicity profile, from occ dumps (fc FC_OCC).
Usage: python3 multprof.py outdir occ_1e5.bin occ_1e6.bin ... (file names must contain the N tag 1eK)"""
import sys, re, numpy as np
out = sys.argv[1]
f1 = open(f"{out}/top20.tsv", "w"); f2 = open(f"{out}/monotone.tsv", "w"); f3 = open(f"{out}/profile_classes.tsv", "w")
f1.write("N\trank\tv\tocc\tocc/occ3\tclass\n")
f2.write("N\t#v<=1e4 with occ(v+1)>occ(v)\tfraction\tfirst 15 such v\t#such v<=100\n")
f3.write("N\tv_bin\tclass\tcount_v\tmean occ/occ3\tmin\tmax\n")
for fn in sys.argv[2:]:
    tag = re.search(r"1e\d+", fn).group(0)
    occ = np.fromfile(fn, dtype=np.uint32).astype(np.int64)
    V = len(occ) - 1
    Vs = min(V, 20001)
    isP = np.ones(Vs + 1, bool); isP[:2] = False
    for i in range(2, int(Vs ** 0.5) + 1):
        if isP[i]: isP[i * i::i] = False
    def cls(v):
        if v < len(isP) and isP[v]: return "prime"
        if v == 4: return "4"
        if v % 2 == 0 and v // 2 < len(isP) and isP[v // 2]: return "2p"
        return "other"
    o3 = occ[3]
    cand = occ.copy(); cand[:3] = -1
    top = np.argsort(-cand[:min(V + 1, 10 ** 8)], kind="stable")[:20]
    for r, v in enumerate(top):
        f1.write(f"{tag}\t{r + 1}\t{v}\t{occ[v]}\t{occ[v] / o3:.4f}\t{cls(int(v))}\n")
    lim = min(10 ** 4, V - 1)
    vs = np.arange(3, lim + 1)
    up = vs[occ[vs + 1] > occ[vs]]
    f2.write(f"{tag}\t{len(up)}\t{len(up) / len(vs):.4f}\t{','.join(map(str, up[:15]))}\t{(up <= 100).sum()}\n")
    for lo, hi in [(3, 10), (10, 100), (100, 1000), (1000, 10001)]:
        for c in ["prime", "2p", "other"]:
            sel = [v for v in range(lo, min(hi, lim + 1)) if cls(v) == c]
            if not sel: continue
            r = occ[sel] / o3
            f3.write(f"{tag}\t[{lo},{hi})\t{c}\t{len(sel)}\t{r.mean():.4f}\t{r.min():.4f}\t{r.max():.4f}\n")
    print(tag, "argmax v>=3:", int(top[0]), "second:", int(top[1]), f"ratio {occ[top[1]] / o3:.4f}")
