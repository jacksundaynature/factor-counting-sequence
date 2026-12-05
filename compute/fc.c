/* fc.c -- exact simulator for OEIS A124056 (factor-counting sequence).
 *
 *   F(0) = 1,  F(n+1) = #{ j <= n : F(j) | F(n) }  (count includes j = n)
 *
 * Maintains occ[d] = #{ j <= n : F(j) = d } and computes F(n+1) = sum_{d | F(n)} occ[d]
 * by enumerating divisors from a smallest-prime-factor sieve.  Since F(n+1) <= n+1,
 * all values are <= N, so occ and spf need N+2 entries (uint32).
 *
 * Usage: fc N [out.bin|-] [cap]
 *   writes F(0..N) as little-endian uint32 to out.bin (if given and not "-") and prints a summary.
 *   cap (optional): bound on values for occ/spf arrays (default N+1); the run aborts if exceeded.
 *   Observed max(F(0..N)) is far below N (about 3.2e6 at N=1e8), so cap ~ 2*N^0.86 suffices.
 * Memory: 8*cap bytes (spf, occ) + 4*N bytes if F is written.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static uint32_t *spf, *occ;

static void sieve(uint32_t M) {
    spf = calloc((size_t)M + 1, sizeof(uint32_t));
    if (!spf) { perror("spf"); exit(1); }
    for (uint64_t i = 2; i <= M; i++) {
        if (spf[i]) continue;
        spf[i] = (uint32_t)i;
        if (i * i <= M)
            for (uint64_t k = i * i; k <= M; k += i)
                if (!spf[k]) spf[k] = (uint32_t)i;
    }
}

/* sum of occ[d] over divisors d of x */
static uint64_t divsum(uint32_t x) {
    uint32_t p[16]; int e[16]; int np = 0;
    while (x > 1) {
        uint32_t q = spf[x]; int c = 0;
        while (x % q == 0) { x /= q; c++; }
        p[np] = q; e[np] = c; np++;
    }
    uint32_t d[2048]; int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) {
        int cur = nd;
        uint32_t pk = 1;
        for (int k = 1; k <= e[i]; k++) {
            pk *= p[i];
            for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk;
        }
    }
    uint64_t s = 0;
    for (int j = 0; j < nd; j++) s += occ[d[j]];
    return s;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: fc N [out.bin]\n"); return 1; }
    uint64_t N = strtoull(argv[1], 0, 10);
    if (argc >= 3 && strcmp(argv[2], "-") != 0 && N > 4000000000ULL) { fprintf(stderr, "N too large to store\n"); return 1; }
    uint64_t cap = N + 1;
    if (argc >= 4) cap = strtoull(argv[3], 0, 10);
    if (cap > N + 1) cap = N + 1;
    int store = (argc >= 3 && strcmp(argv[2], "-") != 0);
    clock_t t0 = clock();
    sieve((uint32_t)cap);
    double ts = (double)(clock() - t0) / CLOCKS_PER_SEC;
    occ = calloc(cap + 1, sizeof(uint32_t));
    uint32_t *F = store ? malloc((N + 1) * sizeof(uint32_t)) : NULL;
    if (!occ || (store && !F)) { perror("alloc"); return 1; }
    if (store) F[0] = 1;
    occ[1] = 1;
    /* FC_OCC=file: dump occ[0..max] (uint32) at the end; FC_S1=file: also first successor s1[v] of every value v */
    uint32_t *s1 = getenv("FC_S1") ? calloc(cap + 1, 4) : NULL;
    uint32_t mx = 1, cur = 1, fm = 2; uint64_t last3 = 0, maxgap3 = 0; double sum = 1;
    uint64_t ck = 10;
    for (uint64_t n = 0; n < N; n++) {
        uint64_t s = divsum(cur);
        if (s > n + 1) { fprintf(stderr, "bound violated at %llu\n", (unsigned long long)n); return 2; }
        if (s > cap) { fprintf(stderr, "cap %llu exceeded at n=%llu\n", (unsigned long long)cap, (unsigned long long)n); return 3; }
        if (s1 && !s1[cur]) s1[cur] = (uint32_t)s;
        cur = (uint32_t)s;
        if (store) F[n + 1] = cur;
        occ[s]++;
        if (s > mx) mx = cur;
        sum += s;
        if (s == 3) { if (last3 && n + 1 - last3 > maxgap3) maxgap3 = n + 1 - last3; last3 = n + 1; }
        if (n + 1 == ck || n + 1 == 2 * ck || n + 1 == 5 * ck) {
            while (fm <= cap && occ[fm]) fm++;
            /* checkpoint line: N, first missing value, max, count of 3, max gap between 3s, mean */
            fprintf(stderr, "CK\t%llu\t%u\t%u\t%u\t%llu\t%.1f\n", (unsigned long long)(n + 1), fm, mx, occ[3],
                    (unsigned long long)maxgap3, sum / (n + 2));
            if (n + 1 == 5 * ck) ck *= 10;
        }
    }
    if (getenv("FC_OCC")) { FILE *g = fopen(getenv("FC_OCC"), "wb"); fwrite(occ, 4, (size_t)mx + 1, g); fclose(g); }
    if (s1) { FILE *g = fopen(getenv("FC_S1"), "wb"); fwrite(s1, 4, (size_t)mx + 1, g); fclose(g); }
    if (getenv("FC_MULT")) { FILE *g = fopen(getenv("FC_MULT"), "w"); fprintf(g, "v\tm\n"); for (uint32_t v = 1; v <= 1000 && v <= cap; v++) fprintf(g, "%u\t%u\n", v, occ[v]); fclose(g); }
    double tt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    if (store) {
        FILE *f = fopen(argv[2], "wb");
        if (!f) { perror("out"); return 1; }
        fwrite(F, sizeof(uint32_t), N + 1, f);
        fclose(f);
    }
    printf("N=%llu max=%u occ3=%u F[N]=%u sieve=%.2fs total=%.2fs\n",
           (unsigned long long)N, mx, occ[3], cur, ts, tt);
    return 0;
}
