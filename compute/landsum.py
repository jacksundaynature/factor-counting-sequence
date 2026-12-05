"""landsum.py -- summarise out/land/landing.tsv (histograms of rho = F(n+1)/X_f(n) per decade).
Usage: python3 landsum.py out/land  -> prints and writes landing_summary.tsv, landing_tail.tsv"""
import sys, collections, math
d = sys.argv[1]
H = collections.defaultdict(lambda: collections.defaultdict(int))
for line in open(f"{d}/landing.tsv").read().split("\n")[1:]:
    if not line: continue
    lo, cls, b, c = line.split("\t")
    H[(int(lo), cls)][float(b)] += int(c)
def q(h, p):
    t = sum(h.values()); acc = 0
    for b in sorted(h):
        acc += h[b]
        if acc >= p * t: return b + 0.025
rows = []; tails = []
for (lo, cls) in sorted(H):
    h = H[(lo, cls)]; t = sum(h.values())
    if t < 100: continue
    gt = lambda x: sum(c for b, c in h.items() if b >= x) / t
    rows.append((lo, cls, t, q(h, .1), q(h, .5), q(h, .9), q(h, .99), gt(1), gt(1.5), gt(2), gt(3), gt(4), gt(19.99)))
    # tail: P(rho >= x) for x = 1, 1.25, ..., 6
    tails.append([lo, cls] + ["%.3g" % gt(1 + 0.25 * i) for i in range(21)])
with open(f"{d}/landing_summary.tsv", "w") as f:
    f.write("decade_lo\tclass\tcount\tq10\tq50\tq90\tq99\tP(rho>=1)\tP(>=1.5)\tP(>=2)\tP(>=3)\tP(>=4)\tP(>=20)\n")
    for r in rows: f.write("\t".join(str(x) if not isinstance(x, float) else "%.4g" % x for x in r) + "\n")
with open(f"{d}/landing_tail.tsv", "w") as f:
    f.write("decade_lo\tclass\t" + "\t".join("P(rho>=%.2f)" % (1 + 0.25 * i) for i in range(21)) + "\n")
    for r in tails: f.write("\t".join(map(str, r)) + "\n")
print(open(f"{d}/landing_summary.tsv").read())
print(open(f"{d}/landing_tail.tsv").read())
