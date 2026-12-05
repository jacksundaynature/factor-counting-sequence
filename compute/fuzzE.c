/* fuzzE.c -- fuzzing the abstract Theorem E (notes/04 §23.1) on synthetic sequences satisfying its axioms:
 *   (A1) a(n) >= 1, (A2) a(n) <= n+1, (A3) the pairs (a(n), a(n+1)) are pairwise distinct, (A4) a(n+1) <= c_n(a(n)) = sum_{d|a(n)} occ_n(d).
 * Finite form checked, for every (Y, D) on a grid:
 *   B = {n < N : a(n+1) > Y}, tau_max = max_{n<=N} tau(a(n)), H = Y / tau_max, Hv = {d : occ_N(d) > H}.
 *   E1: for every n in B some d | a(n) has occ_n(d) > H                 (heavy-divisor existence)
 *   E2: |Hv| <= (N+1)/H
 *   If no d < D lies in Hv:  E3: a(n) in H' = {d k : d in Hv, d >= D, k <= (N+1)/D} for every n in B
 *                            E4: |B2| <= |H'|^2, B2 = {n : n in B and n+1 in B}  (pair injectivity)
 *                            E5: 2|B| - N - 1 <= |B2|
 *   Reported: violations of E1..E5, the fraction |B|/N, whether a small heavy value exists (branch II), and the slack |H'|^2 - |B2|.
 * Strategies (all legal): true rule; random down-choice; cap at a level; prefer multiples of a hub; prefer hub values; mixed.
 * Usage: fuzzE N outfile
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static uint32_t *spf, *occ; static uint64_t NN;
static uint64_t rs = 88172645463325252ULL;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static int divs(uint32_t x, uint32_t *d) {
    uint32_t p[16]; int e[16], np = 0;
    while (x > 1) { uint32_t q = spf[x]; int c = 0; while (x % q == 0) { x /= q; c++; } p[np] = q; e[np] = c; np++; }
    int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
    return nd;
}
/* pair set: open addressing */
static uint64_t *ph; static uint64_t PM;
static int pair_used(uint64_t key) { uint64_t i = (key * 0x9E3779B97F4A7C15ULL) & (PM - 1); while (ph[i]) { if (ph[i] == key) return 1; i = (i + 1) & (PM - 1); } return 0; }
static void pair_add(uint64_t key) { uint64_t i = (key * 0x9E3779B97F4A7C15ULL) & (PM - 1); while (ph[i]) { if (ph[i] == key) return; i = (i + 1) & (PM - 1); } ph[i] = key; }

static uint32_t *a;
/* strategies: 0 true, 1 random uniform [1,c] w.p. p, 2 cap at Ycap, 3 largest multiple of hub h0, 4 largest of a hub set, 5 largest value <= c with smallest prime factor >= 11 */
static void gen(int strat, double par, uint64_t N) {
    memset(occ, 0, 4 * (N + 3)); memset(ph, 0, 8 * PM);
    a[0] = 1; occ[1] = 1;
    uint32_t d[4096];
    for (uint64_t n = 0; n < N; n++) {
        uint32_t x = a[n]; int nd = divs(x, d); uint64_t c = 0; for (int j = 0; j < nd; j++) c += occ[d[j]];
        uint64_t v = c;
        if (strat == 1 && (rnd() % 1000) < par * 1000) v = 1 + rnd() % c;
        else if (strat == 2 && v > par) v = (uint64_t)par;
        else if (strat == 3) { uint64_t h0 = (uint64_t)par; if (c >= h0) v = (c / h0) * h0; }
        else if (strat == 4) { /* hubs: 6 values near par: par, par+1, ... ; take the largest hub <= c */ uint64_t h0 = (uint64_t)par; if (c >= h0) { v = h0 + (c - h0 < 5 ? c - h0 : 5); } }
        else if (strat == 6) { /* keep small values (< D0 = N^0.2) rare: largest w <= c with w >= D0 or occ[w] < par */
            uint64_t D0 = (uint64_t)pow((double)NN, 0.2), w = c;
            while (w > 1 && w < D0 + 0 && occ[w] >= par) w--;
            while (w >= D0 && 0) w--;
            if (w < D0) { uint64_t best = 1; for (uint64_t u = 1; u < D0 && u <= c; u++) if (occ[u] < occ[best]) best = u; if (w < 1 || occ[w] >= par) w = best; }
            v = w; }
        else if (strat == 5) { uint64_t w = c; while (w > 1 && spf[w] < 11) w--; if (w >= 1) v = w; }
        if (v < 1) v = 1;
        while (v > 1 && pair_used(((uint64_t)x << 32) | v)) v--;
        if (pair_used(((uint64_t)x << 32) | v)) { /* try upwards within c */ uint64_t w = v; while (w <= c && pair_used(((uint64_t)x << 32) | w)) w++; if (w > c) { fprintf(stderr, "no legal successor\n"); exit(2); } v = w; }
        pair_add(((uint64_t)x << 32) | v);
        a[n + 1] = (uint32_t)v; occ[v]++;
    }
}

int main(int argc, char **argv) {
    uint64_t N = strtoull(argv[1], 0, 10); NN = N;
    FILE *fo = fopen(argv[2], "w");
    spf = calloc(N + 3, 4); for (uint64_t i = 2; i <= N + 2; i++) if (!spf[i]) for (uint64_t k = i; k <= N + 2; k += i) if (!spf[k]) spf[k] = i;
    occ = calloc(N + 3, 4); a = malloc(4 * (N + 2)); PM = 1; while (PM < 4 * N) PM <<= 1; ph = calloc(PM, 8);
    uint32_t *oc2 = calloc(N + 3, 4), *tau = malloc(4 * (N + 3)); uint8_t *inH = calloc(N + 3, 1);
    uint32_t d[4096];
    for (uint64_t x = 1; x <= N + 2; x++) tau[x] = divs((uint32_t)x, d);
    fprintf(fo, "strategy\tparam\tY\tD\t|B|/N\ttau_max\tH\t|Hv|\t(N+1)/H\tsmall_heavy(d<D)\t|H'|\t|B2|\t|H'|^2\tE1viol\tE2viol\tE3viol\tE4viol\tE5viol\n");
    struct { int s; double p; } runs[] = {{0, 0}, {1, 0.1}, {1, 0.5}, {1, 1.0}, {2, 0}, {3, 0}, {4, 0}, {5, 0}, {6, 2}, {6, 10}, {6, 50}};
    double sq = sqrt((double)N);
    for (int r = 0; r < 11; r++) {
        int s = runs[r].s; double ps[6]; int np = 1; ps[0] = runs[r].p;
        if (s == 2) { ps[0] = pow(N, 0.5); ps[1] = pow(N, 0.7); ps[2] = pow(N, 0.85); np = 3; }
        if (s == 3) { ps[0] = 6; ps[1] = 30; ps[2] = 210; ps[3] = sq; ps[4] = pow(N, 0.6); np = 5; }
        if (s == 4) { ps[0] = sq; ps[1] = pow(N, 0.6); ps[2] = pow(N, 0.7); np = 3; }
        for (int pi = 0; pi < np; pi++) {
            gen(s, ps[pi], N);
            uint64_t mxv = 0; for (uint64_t n = 0; n <= N; n++) if (a[n] > mxv) mxv = a[n];
            uint32_t tmax = 0; for (uint64_t n = 0; n <= N; n++) if (tau[a[n]] > tmax) tmax = tau[a[n]];
            for (double fy = 0.3; fy <= 0.96; fy += 0.15) for (double fd = 0.0; fd < fy; fd += 0.1) {
                double Y = pow((double)N, fy), D = fd == 0 ? 2.0 : pow((double)N, fd), H = Y / tmax;
                /* B, E1 (needs occ_n: replay) */
                memset(oc2, 0, 4 * (N + 3));
                uint64_t Bn = 0, B2 = 0, e1 = 0; int prevB = 0;
                for (uint64_t n = 0; n < N; n++) {
                    oc2[a[n]]++;
                    int inB = a[n + 1] > Y;
                    if (inB) {
                        Bn++;
                        int nd = divs(a[n], d), ok = 0; for (int j = 0; j < nd; j++) if (oc2[d[j]] > H) { ok = 1; break; }
                        if (!ok) e1++;
                    }
                    if (inB && prevB) B2++; /* n-1 in B and n in B: (a(n), a(n+1)) with a(n) > Y? we count pairs n with n, n+1 in B below */
                    prevB = inB;
                }
                oc2[a[N]]++;
                /* B2 as in the proof: n with n in B and n+1 in B, i.e. a(n+1) > Y and a(n+2) > Y; then a(n) in H' (n in B) and a(n+1) in H' (n+1 in B) */
                uint64_t hv = 0, small = 0; for (uint64_t x = 1; x <= mxv; x++) if (oc2[x] > H) { hv++; if (x < D) small++; }
                uint64_t e2 = hv > (N + 1) / H + 1e-9;
                uint64_t Hs = 0, e3 = 0, e4 = 0, e5 = 0;
                if (!small) {
                    memset(inH, 0, N + 3); double kmax = (N + 1) / D;
                    for (uint64_t x = (uint64_t)ceil(D); x <= mxv; x++) if (oc2[x] > H) for (uint64_t k = 1; k <= kmax && x * k <= N + 2; k++) inH[x * k] = 1;
                    for (uint64_t x = 1; x <= N + 2; x++) Hs += inH[x];
                    for (uint64_t n = 0; n < N; n++) if (a[n + 1] > Y && !inH[a[n]]) e3++;
                    if ((double)B2 > (double)Hs * Hs) e4++;
                    if (2.0 * Bn - N - 1 > (double)B2) e5++;
                }
                fprintf(fo, "%d\t%.0f\t%.0f\t%.0f\t%.4f\t%u\t%.2f\t%llu\t%.1f\t%llu\t%llu\t%llu\t%.3g\t%llu\t%llu\t%llu\t%llu\t%llu\n", s, ps[pi], Y, D, (double)Bn / N, tmax, H,
                        (unsigned long long)hv, (N + 1) / H, (unsigned long long)small, (unsigned long long)Hs, (unsigned long long)B2, (double)Hs * Hs,
                        (unsigned long long)e1, (unsigned long long)e2, (unsigned long long)e3, (unsigned long long)e4, (unsigned long long)e5);
                fflush(fo);
            }
        }
    }
    fclose(fo);
    return 0;
}
