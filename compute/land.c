/* land.c -- streaming simulator + landing statistics (runs to 1e10 without storing F).
 * Usage: land N cap outdir
 * Per decade [10^k, 10^{k+1}):
 *   landing.tsv   : histogram of rho_n = F(n+1)/X_f(n) (bins 0.05 up to 20, then overflow),
 *                   separately for first occurrences (disc) and revisits (rev).
 * checkpoints.tsv (20 per decade): S(N)=sum_{j<=N} 1/F(j), X_f, M=m(3), ratios, mass split of S
 *                   by v <= 10,100,1e3,1e4,X_f, L-dom margin m(3)/max_{v!=1,3} m(v),
 *                   S11 sides: E11 = #first occurrences of 2u (u odd>1, all prime factors of u unseen),
 *                   U = #primes seen exactly once; first-occurrence counts by rho class.
 * Also the worst (largest) S/X_f after n > 1000.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static uint32_t *spf, *occ;
static void sieve(uint32_t M) {
    spf = calloc((size_t)M + 1, 4);
    for (uint64_t i = 2; i <= M; i++) {
        if (spf[i]) continue;
        spf[i] = (uint32_t)i;
        if (i * i <= M) for (uint64_t k = i * i; k <= M; k += i) if (!spf[k]) spf[k] = (uint32_t)i;
    }
}
static uint64_t divsum(uint32_t x) {
    uint32_t p[16]; int e[16], np = 0;
    while (x > 1) { uint32_t q = spf[x]; int c = 0; while (x % q == 0) { x /= q; c++; } p[np] = q; e[np] = c; np++; }
    uint32_t d[2048]; int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
    uint64_t s = 0; for (int j = 0; j < nd; j++) s += occ[d[j]];
    return s;
}
#define NB 400
#define BW 0.05
int main(int argc, char **argv) {
    uint64_t N = strtoull(argv[1], 0, 10), cap = strtoull(argv[2], 0, 10);
    const char *dir = argv[3];
    sieve((uint32_t)cap);
    occ = calloc(cap + 1, 4);
    char b[1024];
    snprintf(b, sizeof b, "%s/landing.tsv", dir); FILE *fl = fopen(b, "w");
    snprintf(b, sizeof b, "%s/checkpoints.tsv", dir); FILE *fc = fopen(b, "w");
    fprintf(fl, "decade_lo\tclass\tbin_lo\tcount\n");
    fprintf(fc, "N\tS\tX_f\tM\tmax\tS/X_f\tS/M\tX_f/M\tS_v<=10\tS_v<=100\tS_v<=1e3\tS_v<=1e4\tS_v<X_f\tLdom_ratio\trunner_up\tE11\tU_primes_once\tdisc_total\tdisc_rho<2\tdisc_rho>=2\tdisc_rho>=2_type2u\n");
    static uint64_t h[2][NB + 1];
    uint32_t cur = 1, mx = 1, xf = 2; /* F(0)=1 */
    occ[1] = 1;
    double S = 1.0, worst = 0; uint64_t worst_n = 0;
    uint64_t E11 = 0, U = 0, disc = 0, disc2 = 0, disc2u = 0, disc1 = 0;
    uint32_t ru = 0, ruv = 0;
    uint64_t dlo = 1, dhi = 10;
    /* checkpoints: round(10^(k + i/20)) */
    double lck = 1.0; uint64_t nextck = 10;
    for (uint64_t n = 0; n < N; n++) {
        /* X_f(n): first missing after F(0..n) */
        uint64_t s = divsum(cur);
        if (s > cap) { fprintf(stderr, "cap exceeded at %llu\n", (unsigned long long)n); return 3; }
        uint32_t x = (uint32_t)s;
        int first = occ[x] == 0;
        double rho = (double)x / xf;
        if (n >= 1) { int bi = (int)(rho / BW); if (bi > NB) bi = NB; h[!first][bi]++; }
        if (first) {
            disc++;
            if (rho >= 2) { disc2++; if (x % 2 == 0 && (x / 2) % 2 == 1 && x > 2) disc2u++; } else disc1++;
            if (x % 2 == 0 && (x / 2) % 2 == 1 && x / 2 > 1) {
                uint32_t u = x / 2; int allun = 1;
                while (u > 1) { uint32_t q = spf[u]; if (occ[q]) { allun = 0; break; } while (u % q == 0) u /= q; }
                if (allun) E11++;
            }
        }
        if (spf[x] == x && x > 1) { if (occ[x] == 0) U++; else if (occ[x] == 1) U--; }
        occ[x]++;
        if (x != 3 && x > 1 && occ[x] > ru) { ru = occ[x]; ruv = x; }
        if (x > mx) mx = x;
        while (occ[xf]) xf++;
        S += 1.0 / x;
        cur = x;
        uint64_t t = n + 1; /* index of the new term */
        if (t > 1000) { double r = S / xf; if (r > worst) { worst = r; worst_n = t; } }
        if (t == nextck) {
            double sv[5] = {0}; uint32_t lim[5] = {10, 100, 1000, 10000, xf - 1};
            for (uint32_t v = 1; v < xf || v <= 10000; v++) { if (v > cap) break; double c = (double)occ[v] / v; for (int i = 0; i < 5; i++) if (v <= lim[i]) sv[i] += c; }
            fprintf(fc, "%llu\t%.2f\t%u\t%u\t%u\t%.5f\t%.4f\t%.4f\t%.2f\t%.2f\t%.2f\t%.2f\t%.2f\t%.4f\t%u\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",
                    (unsigned long long)t, S, xf, occ[3], mx, S / xf, S / occ[3], (double)xf / occ[3], sv[0], sv[1], sv[2], sv[3], sv[4],
                    ru ? (double)occ[3] / ru : 0, ruv, (unsigned long long)E11, (unsigned long long)U, (unsigned long long)disc,
                    (unsigned long long)disc1, (unsigned long long)disc2, (unsigned long long)disc2u);
            fflush(fc);
            do { lck += 0.05; nextck = (uint64_t)llround(pow(10, lck)); } while (nextck <= t);
        }
        if (t == dhi - 1 || n + 1 == N) {
            for (int c = 0; c < 2; c++) for (int i = 0; i <= NB; i++) if (h[c][i]) fprintf(fl, "%llu\t%s\t%.2f\t%llu\n", (unsigned long long)dlo, c ? "rev" : "disc", i * BW, (unsigned long long)h[c][i]);
            fflush(fl);
            memset(h, 0, sizeof h); dlo = dhi; dhi *= 10;
        }
    }
    fprintf(fc, "# worst S/X_f for N>1000: %.5f at N=%llu\n", worst, (unsigned long long)worst_n);
    fclose(fc); fclose(fl);
    return 0;
}
