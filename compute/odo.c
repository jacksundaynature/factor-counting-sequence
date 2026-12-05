/* odo.c -- the 1^k seed: state at exit from the odometer window (k, 2k] and the first 10 k^2 steps after exit.
 * Usage: odo k [print_terms]
 * Prints: exit time T (first value > 2k), the occupation numbers of (k,2k] at T, then an event list and a timeline
 * (per k^2/2 window after T): max, first missing value >= k+1, m(r) (r = k+1), share of terms in (k,2k], in (2k,4k], > 4k,
 * new primes, "atoms" (first occurrences with no proper divisor > 1 seen; followed by r).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

int main(int argc, char **argv) {
    uint64_t k = strtoull(argv[1], 0, 10); int pr = argc > 2 ? atoi(argv[2]) : 0;
    uint64_t L = 12 * k * k + 10 * k + 100, cap = L + k + 10;
    uint32_t *spf = calloc(cap + 1, 4);
    for (uint64_t i = 2; i <= cap; i++) if (!spf[i]) for (uint64_t j = i; j <= cap; j += i) if (!spf[j]) spf[j] = i;
    uint32_t *occ = calloc(cap + 1, 4), *a = malloc(4 * (L + k + 1));
    for (uint64_t i = 0; i < k; i++) a[i] = 1;
    occ[1] = k;
    uint64_t T = 0, n;
    uint64_t ev_first_23 = 0, ev_first_atom = 0, ev_first_prime = 0, ev_first_3k = 0, ev_first_4k = 0, ev_first_multk = 0;
    uint32_t first_atom_v = 0, first_prime_v = 0;
    uint64_t win = k * k / 2 > 0 ? k * k / 2 : 1, wstart = 0; uint64_t c_in = 0, c_24 = 0, c_big = 0, c_np = 0, c_atom = 0; uint32_t wmax = 0;
    printf("k=%llu\n", (unsigned long long)k);
    for (n = k - 1; n + 1 < L; n++) {
        uint32_t x = a[n];
        /* divisor sum */
        uint32_t p[16]; int e[16], np = 0; uint32_t z = x;
        while (z > 1) { uint32_t q = spf[z]; int c = 0; while (z % q == 0) { z /= q; c++; } p[np] = q; e[np] = c; np++; }
        uint32_t d[4096]; int nd = 1; d[0] = 1;
        for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int kk = 1; kk <= e[i]; kk++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
        uint64_t s = 0; int properseen = 0;
        for (int j = 0; j < nd; j++) { s += occ[d[j]]; if (d[j] > 1 && d[j] != x && occ[d[j]]) properseen = 1; }
        uint32_t y = (uint32_t)s;
        int first = occ[y] == 0;
        a[n + 1] = y; occ[y]++;
        uint64_t t = n + 1;
        if (!T && y > 2 * k) {
            T = t;
            printf("exit: first value > 2k at n=%llu (k^2+k+1=%llu), value=%u, predecessor=%u\n", (unsigned long long)T, (unsigned long long)(k * k + k + 1), y, x);
            /* occupation of (k,2k] */
            uint32_t mn = UINT32_MAX, mx = 0; uint64_t sum = 0, cnt = 0;
            for (uint64_t v = k + 1; v <= 2 * k; v++) { uint32_t o = occ[v]; if (o < mn) mn = o; if (o > mx) mx = o; sum += o; cnt++; }
            printf("state at exit: occ(1)=%u occ(k)=%u; on (k,2k]: min occ=%u max occ=%u mean=%.2f; occ(k+1)=%u occ(k+2)=%u occ(2k)=%u occ(2k-1)=%u\n",
                   occ[1], occ[k], mn, mx, (double)sum / cnt, occ[k + 1], occ[k + 2], occ[2 * k], occ[2 * k - 1]);
            printf("occ(k+i) for i=1..min(k,12):"); for (uint64_t i = 1; i <= k && i <= 12; i++) printf(" %u", occ[k + i]); printf("\n");
            if (pr) { printf("terms T-%d..T+%d:", pr / 2, pr); for (int64_t i = (int64_t)T - pr / 2; i <= (int64_t)T; i++) printf(" %u", a[i]); printf(" |"); }
            wstart = T;
        }
        if (T) {
            if (pr && t > T && t <= T + (uint64_t)pr) printf(" %u", y);
            if (pr && t == T + (uint64_t)pr) printf("\n");
            if (!ev_first_23 && y > 2 * k && y <= 3 * k && t > T) ev_first_23 = t;
            if (!ev_first_3k && y > 3 * k) ev_first_3k = t;
            if (!ev_first_4k && y > 4 * k) ev_first_4k = t;
            if (!ev_first_multk && y > 2 * k && y % k == 0) ev_first_multk = t;
            if (first && y > 2 * k && spf[y] == y && !ev_first_prime) { ev_first_prime = t; first_prime_v = y; }
            /* atom: x's first occurrence (occ[x]==1) with no proper divisor >1 seen -> successor r */
            if (occ[x] == 1 && !properseen && x > 2 * k && !ev_first_atom) { ev_first_atom = t - 1; first_atom_v = x; }
            if (y > k && y <= 2 * k) c_in++; else if (y <= 4 * k) c_24++; else c_big++;
            if (first && spf[y] == y && y > 1) c_np++;
            if (occ[x] == 1 && !properseen && x > 1) c_atom++;
            if (y > wmax) wmax = y;
            if (t - wstart == win) {
                uint64_t xf = k + 1; while (occ[xf]) xf++;
                printf("  window ending t-T=%7.3f k^2: max/k=%.2f firstmissing>=k+1: (%llu)/k=%.2f m(r)=%u in(k,2k]=%.3f in(2k,4k]=%.3f >4k=%.3f newprimes=%llu atoms=%llu\n",
                       (double)(t - T) / (k * k), (double)wmax / k, (unsigned long long)xf, (double)xf / k, occ[k + 1], (double)c_in / win, (double)c_24 / win,
                       (double)c_big / win, (unsigned long long)c_np, (unsigned long long)c_atom);
                c_in = c_24 = c_big = c_np = c_atom = 0; wstart = t;
                if (t - T >= 10 * k * k) break;
            }
        }
    }
    printf("events (t-T): first value in (2k,3k]: %lld; first >3k: %lld; first >4k: %lld; first multiple of k beyond 2k: %lld; first new prime >2k: %lld (p=%u); first atom beyond window: %lld (x=%u)\n",
           (long long)(ev_first_23 - T), (long long)(ev_first_3k - T), (long long)(ev_first_4k - T), (long long)(ev_first_multk - T), (long long)(ev_first_prime ? ev_first_prime - T : -1),
           first_prime_v, (long long)(ev_first_atom ? ev_first_atom - T : -1), first_atom_v);
    return 0;
}
