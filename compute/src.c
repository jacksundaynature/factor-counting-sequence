/* src.c -- (b) composite sources of small values and (c) seen-density profile / discovery sizes.
 * Usage: src F.bin outdir
 * composite_sources.tsv : for successors j <= 100 produced by a composite w != 4, classify w by shape
 *   (2q, pq, p^2, other), whether this occurrence of w is its first, and the number of proper divisors
 *   d > 1 of w that had already occurred.
 * seen_profile.tsv : at N = 1e7,1e8,1e9 the fraction of integers seen in bins of y/M (M = #3 so far).
 * discovery_size.tsv: distribution of discoveries x (first occurrences) by x/M, per window.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static uint32_t *spf;
int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2;
    spf = calloc(V + 1, 4);
    for (uint64_t i = 2; i <= V; i++) if (!spf[i]) for (uint64_t k = i; k <= V; k += i) if (!spf[k]) spf[k] = i;
    uint32_t *occ = calloc(V + 1, 4);
    /* shape: 0=2q,1=pq(odd p<q),2=p^2,3=p^2 q / other with Omega=3, 4=Omega>=4 ; first: 0/1 ; nseen: 0..7 capped */
    static uint64_t tab[5][2][8]; uint64_t tot_comp = 0;
    static uint64_t tabj[101][5];
    char b[1024];
    snprintf(b, sizeof b, "%s/seen_profile.tsv", argv[2]); FILE *fs = fopen(b, "w");
    fprintf(fs, "N\tM\ty/M_bin_lo\tfrac_seen\n");
    snprintf(b, sizeof b, "%s/discovery_size.tsv", argv[2]); FILE *fd2 = fopen(b, "w");
    fprintf(fd2, "window_lo\tnum_discoveries\tbin_x/M_lo\tfrac\tfrac_prime_in_bin\n");
    uint64_t M = 0;
    uint64_t dw = 1000000; uint64_t dh[64] = {0}, dp[64] = {0}, dn = 0;
    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n];
        int first = occ[x] == 0;
        occ[x]++;
        if (x == 3) M++;
        if (first && n >= dw && M) {
            int bin = (int)((double)x / M * 2); if (bin > 63) bin = 63; /* bins of width 0.5 M */
            dh[bin]++; if (spf[x] == x) dp[bin]++; dn++;
        }
        if (n == 2 * dw - 1) {
            for (int i = 0; i < 64; i++) if (dh[i]) fprintf(fd2, "%llu\t%llu\t%.1f\t%.4f\t%.4f\n", (unsigned long long)dw, (unsigned long long)dn, i * 0.5, (double)dh[i] / dn, (double)dp[i] / dh[i]);
            memset(dh, 0, sizeof dh); memset(dp, 0, sizeof dp); dn = 0; dw *= 10;
        }
        if (n + 1 <= N) {
            uint32_t j = F[n + 1];
            if (j <= 100 && x != 4 && spf[x] != x && x > 1) {
                /* factor x */
                uint32_t y = x, p[16]; int e[16], np = 0, Om = 0;
                while (y > 1) { uint32_t q = spf[y]; int c = 0; while (y % q == 0) { y /= q; c++; } p[np] = q; e[np] = c; np++; Om += c; }
                int sh = (Om == 2) ? (np == 1 ? 2 : (p[0] == 2 ? 0 : 1)) : (Om == 3 ? 3 : 4);
                /* number of proper divisors d>1 already seen (occ counted before this occurrence of x? occ[x] includes current) */
                uint32_t d[4096]; int nd = 1; d[0] = 1;
                for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int t = 0; t < cur; t++) d[nd++] = d[t] * pk; } }
                int ns = 0; for (int t = 0; t < nd; t++) if (d[t] > 1 && d[t] != x && occ[d[t]]) ns++;
                if (ns > 7) ns = 7;
                tab[sh][first][ns]++; tot_comp++; tabj[j][sh]++;
            }
        }
        uint64_t p10 = 1; while (p10 * 10 <= n) p10 *= 10;
        if (n == p10 && n >= 10000000) {
            for (int i = 0; i < 60; i++) {
                double lo = i * 0.5 * M, hi = (i + 1) * 0.5 * M; uint64_t s = 0, c = 0;
                for (uint64_t y = (uint64_t)lo + 1; y <= (uint64_t)hi && y <= V; y++) { c++; if (occ[y]) s++; }
                if (c) fprintf(fs, "%llu\t%llu\t%.1f\t%.4f\n", (unsigned long long)n, (unsigned long long)M, i * 0.5, (double)s / c);
            }
        }
    }
    snprintf(b, sizeof b, "%s/composite_sources.tsv", argv[2]); FILE *fc = fopen(b, "w");
    const char *nm[5] = {"2q", "pq_odd", "p^2", "Omega=3", "Omega>=4"};
    fprintf(fc, "# successors j<=100 produced by composite w!=4: total %llu\nshape\tfirst_occ_of_w\tnum_seen_proper_divisors>1\tcount\tfrac\n", (unsigned long long)tot_comp);
    for (int s = 0; s < 5; s++) for (int f = 0; f < 2; f++) for (int k = 0; k < 8; k++) if (tab[s][f][k]) fprintf(fc, "%s\t%d\t%d\t%llu\t%.4f\n", nm[s], f, k, (unsigned long long)tab[s][f][k], (double)tab[s][f][k] / tot_comp);
    fprintf(fc, "\nj\t2q\tpq_odd\tp^2\tOmega=3\tOmega>=4\n");
    int js[] = {4, 5, 6, 8, 10, 20, 50, 100};
    for (int i = 0; i < 8; i++) { int j = js[i]; fprintf(fc, "%d", j); for (int s = 0; s < 5; s++) fprintf(fc, "\t%llu", (unsigned long long)tabj[j][s]); fprintf(fc, "\n"); }
    fclose(fc); fclose(fs); fclose(fd2);
    return 0;
}
