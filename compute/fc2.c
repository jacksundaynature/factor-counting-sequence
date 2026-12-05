/* fc2.c -- memory-lean streaming simulator for N up to ~1e11 (values up to cap <= 4e9).
 * Smallest prime factor stored as a uint16 index into the primes below 65536 (0 = the number is prime): a composite
 * m <= cap < 65536^2 always has a prime factor below 65536. Memory: 2*cap (spf) + 4*cap (occ) bytes.
 * Usage: fc2 N cap > summary  2> checkpoints   (checkpoint lines every 1,2,5 x 10^k from 1e9)
 * Checkpoint line: CK N m3 m4 m5 X_f max D(distinct values) maxgap3 mean.
 * FC_MULT=file: dump occ(v) for v <= 1000 at the end.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint16_t *sp; static uint32_t primes[6600]; static int npr = 0; static uint32_t *occ;
static inline uint32_t spf(uint32_t x) { uint16_t i = sp[x]; return i ? primes[i] : x; }
static uint64_t divsum(uint32_t x) {
    uint32_t p[16]; int e[16], np = 0;
    while (x > 1) { uint32_t q = spf(x); int c = 0; while (x % q == 0) { x /= q; c++; } p[np] = q; e[np] = c; np++; }
    uint32_t d[2048]; int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
    uint64_t s = 0; for (int j = 0; j < nd; j++) s += occ[d[j]];
    return s;
}
int main(int argc, char **argv) {
    uint64_t N = strtoull(argv[1], 0, 10), cap = strtoull(argv[2], 0, 10);
    /* primes < 65536, index from 1 */
    uint8_t small[65536] = {0};
    primes[0] = 0;
    for (uint32_t i = 2; i < 65536; i++) if (!small[i]) { primes[++npr] = i; for (uint32_t k = i * i; k < 65536 && i < 256; k += i) small[k] = 1; }
    sp = calloc(cap + 1, 2); occ = calloc(cap + 1, 4);
    if (!sp || !occ) { perror("alloc"); return 1; }
    for (int i = 1; i <= npr; i++) { uint64_t p = primes[i]; for (uint64_t k = p * p; k <= cap; k += p) if (!sp[k]) sp[k] = (uint16_t)i; }
    fprintf(stderr, "sieve done\n");
    occ[1] = 1;
    uint32_t cur = 1, mx = 1, fm = 2; uint64_t last3 = 0, maxgap3 = 0, distinct = 1; double sum = 1;
    uint64_t ck = 1000000000ULL;
    for (uint64_t n = 0; n < N; n++) {
        uint64_t s = divsum(cur);
        if (s > cap) { fprintf(stderr, "cap exceeded at %llu\n", (unsigned long long)n); return 3; }
        cur = (uint32_t)s;
        if (!occ[s]) distinct++;
        occ[s]++;
        if (s > mx) mx = cur;
        sum += s;
        if (s == 3) { if (last3 && n + 1 - last3 > maxgap3) maxgap3 = n + 1 - last3; last3 = n + 1; }
        uint64_t t = n + 1;
        if (t == ck || t == 2 * ck || t == 5 * ck || t == N) {
            while (fm <= cap && occ[fm]) fm++;
            fprintf(stderr, "CK\t%llu\t%u\t%u\t%u\t%u\t%u\t%llu\t%llu\t%.1f\n", (unsigned long long)t, occ[3], occ[4], occ[5], fm, mx,
                    (unsigned long long)distinct, (unsigned long long)maxgap3, sum / (t + 1));
            fflush(stderr);
            if (t == 5 * ck) ck *= 10;
        }
    }
    if (getenv("FC_MULT")) { FILE *g = fopen(getenv("FC_MULT"), "w"); fprintf(g, "v\tm\n"); for (uint32_t v = 1; v <= 1000; v++) fprintf(g, "%u\t%u\n", v, occ[v]); fclose(g); }
    printf("N=%llu max=%u occ3=%u F[N]=%u distinct=%llu\n", (unsigned long long)N, mx, occ[3], cur, (unsigned long long)distinct);
    return 0;
}
