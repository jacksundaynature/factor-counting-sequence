/* ladder.c -- seed of k ones: find the first time a value > 2k appears (end of the "odometer" transient), and check
 * that before it every successor equals k + occ(x) + [k | x, x > k] ... (reports violations of a_{n+1} = k + occ_n(a_n)
 * for a_n not divisible by k).  Usage: ladder k Nmax */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
    uint64_t k = strtoull(argv[1], 0, 10), Nmax = strtoull(argv[2], 0, 10), cap = Nmax + k + 2;
    uint32_t *occ = calloc(cap + 1, 4);
    occ[1] = k; uint64_t x = 1, viol = 0, n;
    uint64_t first_big = 0, distinct = 1;
    for (n = k - 1; n < Nmax; n++) {
        uint64_t s = 0;
        for (uint64_t d = 1; d * d <= x; d++) if (x % d == 0) { s += occ[d]; if (d * d != x) s += occ[x / d]; }
        if (x > k && x % k && first_big == 0 && s != k + occ[x]) viol++;
        if (s > cap) break;
        if (!occ[s]) distinct++;
        occ[s]++; x = s;
        if (s > 2 * k && !first_big) { first_big = n + 1; break; }
    }
    printf("k=%llu first value >2k at n=%llu (n/k^2=%.3f) violations_before=%llu distinct=%llu\n", (unsigned long long)k, (unsigned long long)first_big,
           (double)first_big / (k * k), (unsigned long long)viol, (unsigned long long)distinct);
    return 0;
}
