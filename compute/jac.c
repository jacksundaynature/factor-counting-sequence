/* jac.c -- primes that have appeared, W(T) = product of appeared primes, and Jacobsthal-type runs.
 * Usage: jac F.bin outdir
 * appeared.tsv : T, m(T) = #appeared primes, largest appeared prime, smallest non-appeared prime q(T), delta(T) = prod(1-1/p)
 *                over appeared p, e^{-gamma}/log q(T), ratio.
 * jacobsthal.tsv : T, N in {T, 10T, T^2} (N <= 1e10), g(T,N) = longest run of consecutive integers in [1,N] sharing a factor
 *                with W(T), where it ends, (log q)^2, number of W-coprime integers in [1,N].
 * minimal.tsv : composite first occurrences with no seen prime factor / no seen proper divisor > 1 (counts, last time).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    const char *dir = argv[2]; char b[1024];
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2;
    uint32_t *spf = calloc(V + 1, 4);
    for (uint64_t i = 2; i <= V; i++) if (!spf[i]) for (uint64_t k = i; k <= V; k += i) if (!spf[k]) spf[k] = i;
    uint64_t *tp = malloc(8 * (V + 1)); for (uint64_t i = 0; i <= V; i++) tp[i] = UINT64_MAX; /* first appearance time of each value */
    uint8_t *seen = calloc(V + 1, 1);
    uint64_t comp_noprime = 0, comp_nodiv = 0, last_noprime = 0, last_nodiv = 0;
    uint32_t d[4096];
    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n];
        if (!seen[x]) {
            tp[x] = n;
            if (x > 1 && spf[x] != x) {
                /* composite first occurrence: does it have a seen prime factor? a seen proper divisor > 1? */
                uint32_t y = x, p[16]; int e[16], np = 0, haspr = 0;
                while (y > 1) { uint32_t q = spf[y]; int c = 0; while (y % q == 0) { y /= q; c++; } p[np] = q; e[np] = c; np++; if (seen[q]) haspr = 1; }
                int nd = 1; d[0] = 1;
                for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
                int hasd = 0; for (int j = 0; j < nd; j++) if (d[j] > 1 && d[j] != x && seen[d[j]]) { hasd = 1; break; }
                if (!haspr) { comp_noprime++; last_noprime = n; }
                if (!hasd) { comp_nodiv++; last_nodiv = n; }
            }
            seen[x] = 1;
        }
    }
    snprintf(b, sizeof b, "%s/minimal.tsv", dir); FILE *fm = fopen(b, "w");
    fprintf(fm, "composite first occurrences with no seen prime factor: %llu (last at n=%llu)\ncomposite first occurrences with no seen proper divisor > 1: %llu (last at n=%llu)\n",
            (unsigned long long)comp_noprime, (unsigned long long)last_noprime, (unsigned long long)comp_nodiv, (unsigned long long)last_nodiv);
    fclose(fm);
    /* checkpoints */
    uint64_t Ts[] = {1000, 3000, 10000, 30000, 100000, 300000, 1000000, 3000000, 10000000, 30000000, 100000000, 300000000, 1000000000};
    int nT = sizeof Ts / sizeof Ts[0];
    snprintf(b, sizeof b, "%s/appeared.tsv", dir); FILE *fa = fopen(b, "w");
    fprintf(fa, "T\tm(T)\tlargest_appeared_prime\tq(T)=smallest_non_appeared_prime\tdelta(T)\te^-gamma/log q\tratio\t#appeared primes > q\n");
    snprintf(b, sizeof b, "%s/jacobsthal.tsv", dir); FILE *fj = fopen(b, "w");
    fprintf(fj, "T\tN\tg(T,N) beyond the initial segment [2,q-1]\trun_end\tg beyond the largest appeared prime P\trun_end\tP\t(log q)^2\t(log N)^2\tq\t#W-coprime in [1,N]\n");
    const double eg = exp(-0.5772156649015329);
    uint32_t *plist = malloc(4 * (V + 1));
    for (int ti = 0; ti < nT; ti++) {
        uint64_t T = Ts[ti]; if (T > N) break;
        uint64_t m = 0, np = 0, above = 0; uint32_t largest = 0, q = 0; double ld = 0;
        for (uint32_t p = 2; p <= V; p++) if (spf[p] == p) {
            if (tp[p] <= T) { m++; largest = p; ld += log1p(-1.0 / p); plist[np++] = p; }
            else if (!q) q = p;
        }
        if (!q) q = V + 1;
        for (uint64_t i = 0; i < np; i++) if (plist[i] > q) above++;
        double delta = exp(ld), mert = eg / log((double)q);
        fprintf(fa, "%llu\t%llu\t%u\t%u\t%.6g\t%.6g\t%.4f\t%llu\n", (unsigned long long)T, (unsigned long long)m, largest, q, delta, mert, delta / mert, (unsigned long long)above);
        fflush(fa);
        uint64_t Nl[3] = {T, 10 * T, T * T};
        for (int k = 0; k < 3; k++) {
            uint64_t NN = Nl[k]; if (NN > 10000000000ULL) continue;
            uint64_t B = 1 << 24; uint8_t *mark = malloc(B);
            uint64_t run = 0, best = 0, bestend = 0, cop = 0, best2 = 0, bestend2 = 0;
            for (uint64_t lo = 1; lo <= NN; lo += B) {
                uint64_t hi = lo + B; if (hi > NN + 1) hi = NN + 1;
                memset(mark, 0, hi - lo);
                for (uint64_t i = 0; i < np; i++) { uint64_t p = plist[i]; if (p >= hi) break; uint64_t s = ((lo + p - 1) / p) * p; for (uint64_t x = s; x < hi; x += p) mark[x - lo] = 1; }
                for (uint64_t x = lo; x < hi; x++) {
                    if (mark[x - lo]) { run++; if (run > best && x > q) { best = run; bestend = x; } if (run > best2 && x - run + 1 > largest) { best2 = run; bestend2 = x; } }
                    else { run = 0; cop++; }
                }
            }
            free(mark);
            fprintf(fj, "%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%u\t%.1f\t%.1f\t%u\t%llu\n", (unsigned long long)T, (unsigned long long)NN, (unsigned long long)best,
                    (unsigned long long)bestend, (unsigned long long)best2, (unsigned long long)bestend2, largest, log((double)q) * log((double)q), log((double)NN) * log((double)NN), q, (unsigned long long)cop);
            fflush(fj);
        }
    }
    fclose(fa); fclose(fj);
    return 0;
}
