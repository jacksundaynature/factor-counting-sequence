/* sq.c -- (1) q(n)^2 vs M_n and X_f(n)^2 vs M_n along the run; (2) spf(x)/q(n) for composite first occurrences;
 * (3) first-appearance times t(p) of primes vs p.   Usage: sq F.bin outdir
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    const char *dir = argv[2]; char b[1024];
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2;
    uint32_t *spf = calloc(V + 1, 4);
    for (uint64_t i = 2; i <= V; i++) if (!spf[i]) for (uint64_t k = i; k <= V; k += i) if (!spf[k]) spf[k] = i;
    uint8_t *seen = calloc(V + 1, 1);
    uint64_t *tp = malloc(8 * (V + 1));
    uint32_t q = 2, xf = 1, M = 0;
    double minr1 = 1e300, minr2 = 1e300; uint64_t argr1 = 0, argr2 = 0, lastfail1 = 0, lastfail2 = 0, nfail1 = 0, nfail2 = 0;
    double minr1_late = 1e300; uint64_t argr1_late = 0;
    double maxsq[12] = {0}; uint64_t ncomp[12] = {0}; uint32_t maxsq_x[12] = {0}; uint64_t maxsq_n[12] = {0};
    snprintf(b, sizeof b, "%s/qsq_checkpoints.tsv", dir); FILE *fc = fopen(b, "w");
    fprintf(fc, "n\tq(n)\tX_f(n)\tM_n\tq^2/M\tX_f^2/M\tm3\tq^2/M/m3\n");
    uint64_t ck = 10; uint32_t m3 = 0;
    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n];
        if (x == 3) m3++;
        if (!seen[x]) {
            /* composite first occurrence: spf(x) vs q at this time (before x is marked) */
            if (x > 3 && spf[x] != x) {
                int dec = n ? (int)log10((double)n) : 0;
                double r = (double)spf[x] / q;
                ncomp[dec]++;
                if (r > maxsq[dec]) { maxsq[dec] = r; maxsq_x[dec] = x; maxsq_n[dec] = n; }
            }
            seen[x] = 1; tp[x] = n;
            while (seen[q] || spf[q] != q) q++;
            while (seen[xf]) xf++;
        }
        if (x > M) M = x;
        if (n >= 1) {
            double r1 = (double)q * q / M, r2 = (double)xf * xf / M;
            if (r1 < minr1) { minr1 = r1; argr1 = n; }
            if (r2 < minr2) { minr2 = r2; argr2 = n; }
            if ((uint64_t)q * q <= M) { nfail1++; lastfail1 = n; }
            if ((uint64_t)xf * xf <= M) { nfail2++; lastfail2 = n; }
            if (n >= 1000 && r1 < minr1_late) { minr1_late = r1; argr1_late = n; }
        }
        if (n == ck) {
            fprintf(fc, "%llu\t%u\t%u\t%u\t%.1f\t%.1f\t%u\t%.3f\n", (unsigned long long)n, q, xf, M, (double)q * q / M, (double)xf * xf / M, m3, (double)q * q / M / (m3 ? m3 : 1));
            ck *= 10;
        }
    }
    fprintf(fc, "# min q^2/M over n>=1: %.4f at n=%llu; q^2 <= M at %llu times, last n=%llu\n", minr1, (unsigned long long)argr1, (unsigned long long)nfail1, (unsigned long long)lastfail1);
    fprintf(fc, "# min X_f^2/M over n>=1: %.4f at n=%llu; X_f^2 <= M at %llu times, last n=%llu\n", minr2, (unsigned long long)argr2, (unsigned long long)nfail2, (unsigned long long)lastfail2);
    fprintf(fc, "# min q^2/M over n>=1000: %.4f at n=%llu\n", minr1_late, (unsigned long long)argr1_late);
    fclose(fc);
    snprintf(b, sizeof b, "%s/spf_vs_q.tsv", dir); FILE *fs = fopen(b, "w");
    fprintf(fs, "decade\t#composite first occurrences\tmax spf(x)/q(n)\tat x\tat n\n");
    for (int i = 0; i < 12; i++) if (ncomp[i]) fprintf(fs, "1e%d\t%llu\t%.6f\t%u\t%llu\n", i, (unsigned long long)ncomp[i], maxsq[i], maxsq_x[i], (unsigned long long)maxsq_n[i]);
    fclose(fs);
    /* (3) first appearance of primes p <= q(N) (all appeared) */
    snprintf(b, sizeof b, "%s/prime_times.tsv", dir); FILE *fp = fopen(b, "w");
    fprintf(fp, "p range\t#primes\tmedian t/p\tmax t/p\tmax t/p^1.1\tmax t/p^1.2\tmedian log(t/p)/loglog p\tmax log(t/p)/loglog p\tworst p (max t/p)\n");
    for (uint32_t lo = 10; lo < q; lo *= 10) {
        uint32_t hi = lo * 10 > q ? q : lo * 10;
        double *r = malloc(sizeof(double) * (hi - lo)), *e = malloc(sizeof(double) * (hi - lo)); uint64_t c = 0;
        double mx1 = 0, mx11 = 0, mx12 = 0, mxe = -1e9; uint32_t worst = 0;
        for (uint32_t p = lo; p < hi; p++) if (spf[p] == p) {
            double t = (double)tp[p]; double rr = t / p;
            r[c] = rr; e[c] = log(rr) / log(log((double)p));
            if (rr > mx1) { mx1 = rr; worst = p; }
            if (t / pow(p, 1.1) > mx11) mx11 = t / pow(p, 1.1);
            if (t / pow(p, 1.2) > mx12) mx12 = t / pow(p, 1.2);
            if (e[c] > mxe) mxe = e[c];
            c++;
        }
        qsort(r, c, 8, cmpd);
        double medr = r[c / 2];
        qsort(e, c, 8, cmpd);
        fprintf(fp, "[%u,%u)\t%llu\t%.2f\t%.2f\t%.3f\t%.3f\t%.3f\t%.3f\t%u\n", lo, hi, (unsigned long long)c, medr, mx1, mx11, mx12, e[c / 2], mxe, worst);
        free(r); free(e);
        if (hi == q) break;
    }
    fclose(fp);
    return 0;
}
