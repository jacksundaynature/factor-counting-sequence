/* gen.c -- the factor-counting rule with an arbitrary finite seed list L = (L_0, ..., L_{k-1}) of positive integers.
 * Rule: a_i = L_i for i < k; for n >= k-1, a_{n+1} = #{ j <= n : a_j | a_n } (the count includes j = n, so it is >= 1;
 * 0 never occurs). With L = (1) this is A124056 (F(0)=1).
 * Without a 1 in the seed the count can be 1 (a first occurrence none of whose divisors has occurred), after which 1 is
 * an entry and all later counts are >= 2.  The "renewal value" r = (#1 entries) + 1 is the successor of a first
 * occurrence with no earlier divisor > 1 (for L=(1): r = 3, since #1 = 2 after F(1)=1).
 * Usage: gen N maxseed < seeds.txt   (one seed per line, entries separated by spaces/commas)
 * Output (stdout, TSV): seed, N, ones, r, m(r), m(r) at N/10, most frequent value v*>1 and m(v*), X_f(N/10), X_f(N),
 *   max, min on [N/2,N], #F<=10 on [N/2,N], new primes (first occurrences of primes) in (N/2,N], gcd of terms in
 *   (N/2,N], period of the last 2000 terms if periodic (0 otherwise), first 16 terms.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint32_t *spf, *occ;
static uint64_t gcdu(uint64_t a, uint64_t b) { while (b) { uint64_t t = a % b; a = b; b = t; } return a; }
static uint64_t divsum(uint32_t x) {
    uint32_t p[16]; int e[16], np = 0;
    while (x > 1) { uint32_t q = spf[x]; int c = 0; while (x % q == 0) { x /= q; c++; } p[np] = q; e[np] = c; np++; }
    uint32_t d[2048]; int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
    uint64_t s = 0; for (int j = 0; j < nd; j++) s += occ[d[j]];
    return s;
}
int main(int argc, char **argv) {
    uint64_t N = strtoull(argv[1], 0, 10), maxseed = strtoull(argv[2], 0, 10);
    uint64_t cap = N + 1000 + maxseed + 2;
    spf = calloc(cap + 1, 4);
    for (uint64_t i = 2; i <= cap; i++) { if (spf[i]) continue; spf[i] = i; if (i * i <= cap) for (uint64_t k = i * i; k <= cap; k += i) if (!spf[k]) spf[k] = i; }
    occ = calloc(cap + 1, 4);
    uint32_t *a = malloc(sizeof(uint32_t) * (N + 1000));
    static char line[1 << 20];
    printf("seed\tN\tones\tr\tm(r)\tm(r)@N/10\tvstar\tm(vstar)\tXf@N/10\tXf@N\tmax\tmin[N/2,N]\t#<=10[N/2,N]\tnewprimes(N/2,N]\tgcd(N/2,N]\tperiod\tfirst_terms\n");
    while (fgets(line, sizeof line, stdin)) {
        uint64_t k = 0; char *s = line;
        while (*s) { while (*s && (*s < '0' || *s > '9')) s++; if (!*s) break; a[k++] = (uint32_t)strtoul(s, &s, 10); }
        if (!k) continue;
        memset(occ, 0, (cap + 1) * 4);
        for (uint64_t i = 0; i < k; i++) occ[a[i]]++;
        uint64_t L = N; /* total length of the sequence: indices 0..L-1 */
        if (L < k) L = k;
        uint64_t mr10 = 0, xf10 = 0, half = L / 2, newp = 0, small = 0, g = 0; uint32_t mn = UINT32_MAX;
        int bad = 0;
        for (uint64_t n = k - 1; n + 1 < L; n++) {
            uint64_t v = divsum(a[n]);
            if (v > cap) { bad = 1; break; }
            a[n + 1] = (uint32_t)v;
            if (n + 1 > half) { if (occ[v] == 0 && spf[v] == v && v > 1) newp++; if (v < mn) mn = v; if (v <= 10) small++; g = gcdu(g, v); }
            occ[v]++;
            if (n + 1 == L / 10) { uint32_t ones = occ[1]; mr10 = occ[ones + 1]; uint64_t x = 1; while (occ[x]) x++; xf10 = x; }
        }
        if (bad) { printf("%s\tCAP\n", line); continue; }
        uint32_t ones = occ[1], r = ones + 1; uint64_t xf = 1; while (occ[xf]) xf++;
        uint32_t mx = 0, vs = 0; for (uint64_t i = 0; i < L; i++) if (a[i] > mx) mx = a[i];
        for (uint32_t v = 2; v <= mx; v++) if (occ[v] > occ[vs] || vs == 0) vs = v;
        int period = 0;
        for (int p = 1; p <= 500 && !period; p++) { int ok = 1; for (uint64_t i = L - 2000; i < L; i++) if (a[i] != a[i - p]) { ok = 0; break; } if (ok) period = p; }
        line[strcspn(line, "\n")] = 0;
        printf("%s\t%llu\t%u\t%u\t%u\t%llu\t%u\t%u\t%llu\t%llu\t%u\t%u\t%llu\t%llu\t%llu\t%d\t", line, (unsigned long long)L, ones, r, occ[r], (unsigned long long)mr10, vs, occ[vs],
               (unsigned long long)xf10, (unsigned long long)xf, mx, mn, (unsigned long long)small, (unsigned long long)newp, (unsigned long long)g, period);
        for (int i = 0; i < 16 && i < (int)L; i++) printf("%u%s", a[i], i < 15 ? "," : "\n");
        fflush(stdout);
    }
    return 0;
}
