/* t123.c -- theorist requests T1-T3 (an internal request list) on a stored run (use the 1e8 file).
 * Usage: t123 F.bin outdir
 * T1 soft_barrier.tsv : N in {1e6,1e7,1e8}, g in {10,30,100,...} up to fm(N):
 *      Z_g = #{s<=N : F(s+1) < g}, HZ_g = sum_{s<=N, F(s+1)<g} 1/F(s), H_N = sum_{j<=N} 1/F(j); ratios.
 * T2 barrier_density.tsv : N = 1e7, g in {fm/2, fm}: fraction of x in [g,4g] with D_{N/2}(x) >= g-1, and the same
 *      fraction over the terms F(n), n in (N/2, N] (with multiplicity) and over the distinct values occurring there.
 * T3 hc_terms.tsv : n <= N (1e7, 1e8) with Omega(F(n)) >= c ln F / ln ln F (F >= 3), c = 0.5, 0.75, 1: counts per decade,
 *      gap statistics, longest run with Omega < 0.75 ln F/ln ln F per decade, first positions.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static uint32_t *spf;
static int Omega(uint32_t x) { int c = 0; while (x > 1) { x /= spf[x]; c++; } return c; }
static uint64_t Dsum(uint32_t x, const uint32_t *occ) {
    uint32_t p[16]; int e[16], np = 0;
    while (x > 1) { uint32_t q = spf[x]; int c = 0; while (x % q == 0) { x /= q; c++; } p[np] = q; e[np] = c; np++; }
    uint32_t d[2048]; int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
    uint64_t s = 0; for (int j = 0; j < nd; j++) s += occ[d[j]]; return s;
}
static int cmpu(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return (x > y) - (x < y); }

int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    const char *dir = argv[2]; char b[1024];
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2;
    spf = calloc(V * 4 + 1, 4);
    for (uint64_t i = 2; i <= (uint64_t)V * 4; i++) if (!spf[i]) for (uint64_t k = i; k <= (uint64_t)V * 4; k += i) if (!spf[k]) spf[k] = i;
    /* ---------- T1 ---------- */
    snprintf(b, sizeof b, "%s/soft_barrier.tsv", dir); FILE *f1 = fopen(b, "w");
    fprintf(f1, "N\tfm(N)\tg\tZ_g\tHZ_g\tH_N\tHZ_g/g\tH_N/g\tZ_g/g^2\n");
    double gl[32]; int ng = 0; for (double g = 10; g < 1e8; g *= sqrt(10.0)) gl[ng++] = round(g / (fabs(log10(g) - round(log10(g))) < 1e-9 ? 1 : 1));
    /* grid 10, 32, 100, 316, ... (half-decades) */
    uint64_t Z[32] = {0}; double HZ[32] = {0}, H = 0;
    uint8_t *seen = calloc(V + 2, 1); uint32_t fm = 1;
    uint64_t snap = 1000000;
    for (uint64_t s = 0; s <= N; s++) {
        uint32_t x = F[s]; H += 1.0 / x; seen[x] = 1; while (seen[fm]) fm++;
        if (s < N) { uint32_t y = F[s + 1]; for (int i = 0; i < ng; i++) if (y < gl[i]) { Z[i]++; HZ[i] += 1.0 / x; } }
        if (s == snap) {
            for (int i = 0; i < ng && gl[i] <= fm; i++) {
                double g = gl[i];
                /* Z and HZ include the pair (s, s+1) only for s < snap: subtract the last increment */
                uint64_t z = Z[i]; double hz = HZ[i]; if (s < N && F[s + 1] < g) { z--; hz -= 1.0 / x; }
                fprintf(f1, "%llu\t%u\t%.0f\t%llu\t%.2f\t%.2f\t%.5f\t%.5f\t%.5f\n", (unsigned long long)s, fm, g, (unsigned long long)z, hz, H, hz / g, H / g, z / (g * g));
            }
            snap *= 10;
        }
    }
    fclose(f1);
    /* ---------- T2 (N = 1e7) ---------- */
    uint64_t N2 = 10000000; if (N2 > N) N2 = N;
    uint32_t *occ = calloc(V + 2, 4); memset(seen, 0, V + 2);
    for (uint64_t s = 0; s <= N2 / 2; s++) occ[F[s]]++;
    uint32_t fmN = 1; { uint8_t *sn = calloc(V + 2, 1); for (uint64_t s = 0; s <= N2; s++) sn[F[s]] = 1; while (sn[fmN]) fmN++; free(sn); }
    snprintf(b, sizeof b, "%s/barrier_density.tsv", dir); FILE *f2 = fopen(b, "w");
    fprintf(f2, "N\tfm(N)\tg\tfrac_x_in_[g,4g]_with_D_{N/2}(x)>=g-1\tfrac_terms_(N/2,N]\tfrac_distinct_values_(N/2,N]\tterms_in_(N/2,N]_with_x>=g:frac\n");
    for (int k = 0; k < 2; k++) {
        uint32_t g = k == 0 ? fmN / 2 : fmN;
        uint64_t lo = g, hi = 4ULL * g, cnt = 0, tot = 0;
        uint32_t *D = calloc(hi - lo + 1, 4);
        for (uint32_t d = 1; d <= hi; d++) if (d <= V && occ[d]) { uint64_t m0 = ((lo + d - 1) / d) * d; for (uint64_t m = m0; m <= hi; m += d) D[m - lo] += occ[d]; }
        for (uint64_t x = lo; x <= hi; x++) { tot++; if (D[x - lo] >= g - 1) cnt++; }
        uint64_t tc = 0, tt = 0, dc = 0, dt = 0, tge = 0, tgec = 0; uint8_t *sn = calloc(V + 2, 1);
        for (uint64_t n = N2 / 2 + 1; n <= N2; n++) {
            uint32_t x = F[n]; int ok = Dsum(x, occ) >= g - 1; tt++; tc += ok;
            if (x >= g) { tge++; tgec += ok; }
            if (!sn[x]) { sn[x] = 1; dt++; dc += ok; }
        }
        fprintf(f2, "%llu\t%u\t%u\t%.5f\t%.5f\t%.5f\t%.5f\n", (unsigned long long)N2, fmN, g, (double)cnt / tot, (double)tc / tt, (double)dc / dt, tge ? (double)tgec / tge : 0);
        free(D); free(sn);
    }
    fclose(f2);
    /* ---------- T3 ---------- */
    snprintf(b, sizeof b, "%s/hc_terms.tsv", dir); FILE *f3 = fopen(b, "w");
    double cs[3] = {0.5, 0.75, 1.0};
    uint64_t *pos = malloc(sizeof(uint64_t) * (N + 1));
    for (int ci = 0; ci < 3; ci++) {
        uint64_t np = 0, dec_cnt[12] = {0}, run = 0, longest[12] = {0}, longest_end[12] = {0};
        for (uint64_t n = 0; n <= N; n++) {
            uint32_t x = F[n]; int hc = 0;
            if (x >= 3) { double t = cs[ci] * log(x) / log(log(x)); hc = Omega(x) >= t; }
            int dec = n ? (int)floor(log10((double)n)) : 0;
            if (hc) { pos[np++] = n; dec_cnt[dec]++; }
            if (cs[ci] == 0.75) { if (!hc) { run++; if (run > longest[dec]) { longest[dec] = run; longest_end[dec] = n; } } else run = 0; }
        }
        fprintf(f3, "# c=%.2f: %llu terms n<=%llu with Omega(F(n)) >= c lnF/lnlnF\n", cs[ci], (unsigned long long)np, (unsigned long long)N);
        fprintf(f3, "c\tdecade\tcount\tfrac_of_decade%s\n", cs[ci] == 0.75 ? "\tlongest_run_without(ends_in_decade)\trun_end" : "");
        for (int d = 0; d <= (int)log10((double)N); d++) {
            double len = (d == 0) ? 10 : 9 * pow(10, d); if (pow(10, d + 1) > N + 1) len = N + 1 - pow(10, d);
            fprintf(f3, "%.2f\t1e%d\t%llu\t%.3g", cs[ci], d, (unsigned long long)dec_cnt[d], dec_cnt[d] / len);
            if (cs[ci] == 0.75) fprintf(f3, "\t%llu\t%llu", (unsigned long long)longest[d], (unsigned long long)longest_end[d]);
            fprintf(f3, "\n");
        }
        if (np > 2) {
            uint64_t *g = malloc(8 * np); for (uint64_t i = 1; i < np; i++) g[i - 1] = pos[i] - pos[i - 1];
            /* gaps in the last decade only */
            uint64_t a = 0; while (a < np && pos[a] < N / 10) a++;
            uint64_t m = 0; for (uint64_t i = a + 1; i < np; i++) g[m++] = pos[i] - pos[i - 1];
            if (m > 10) { qsort(g, m, 8, cmpu); double mu = 0; for (uint64_t i = 0; i < m; i++) mu += g[i]; mu /= m;
                fprintf(f3, "gaps in [N/10,N]: n=%llu mean=%.2f median=%llu q90=%llu q99=%llu max=%llu\n", (unsigned long long)m, mu, (unsigned long long)g[m / 2],
                        (unsigned long long)g[(uint64_t)(0.9 * m)], (unsigned long long)g[(uint64_t)(0.99 * m)], (unsigned long long)g[m - 1]); }
            fprintf(f3, "first positions:"); for (uint64_t i = 0; i < np && i < 15; i++) fprintf(f3, " %llu(F=%u)", (unsigned long long)pos[i], F[pos[i]]); fprintf(f3, "\n");
            free(g);
        }
        fprintf(f3, "\n");
    }
    fclose(f3);
    return 0;
}
