# adversarial hill climb over seeds for proj_{2,3}: minimise the coprime fraction in (N/2, N] (N = 1e5), then re-test at 1e7
import random, subprocess, sys, os
random.seed(11)
tmp = sys.argv[1]
def evaluate(seeds, N=100000):
    open(tmp, 'w').write('\n'.join(','.join(map(str, s)) for s in seeds) + '\n')
    out = subprocess.run(['./projS', str(N), '2,3', '-', tmp], capture_output=True, text=True).stdout.split('\n')[1:]
    return [(float(l.split('\t')[1]), int(l.split('\t')[3])) for l in out if l]
pop = [[random.randint(1, 30) for _ in range(random.randint(1, 6))] for _ in range(200)]
best = []
for gen in range(25):
    sc = evaluate(pop)
    ranked = sorted(zip(sc, pop), key=lambda t: t[0][0])
    best = ranked[:20]
    pop = [s for _, s in best]
    while len(pop) < 200:
        s = list(random.choice(best)[1])
        r = random.random()
        if r < 0.4: s[random.randrange(len(s))] = random.choice([random.randint(1, 30), random.choice([2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27])])
        elif r < 0.7 and len(s) < 6: s.insert(random.randrange(len(s) + 1), random.randint(1, 30))
        elif len(s) > 1: s.pop(random.randrange(len(s)))
        pop.append(s)
    print(gen, best[0][0], best[0][1], flush=True)
final = evaluate([s for _, s in best[:10]], N=10000000)
for (f, l), (_, s) in zip(final, best[:10]): print('1e7:', s, f, l)
