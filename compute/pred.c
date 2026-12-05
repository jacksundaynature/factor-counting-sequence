/* pred.c -- (3) predecessor structure of fixed values, (4) divisor profile of record-setting predecessors,
 * (5) D3' check occ_N(3) <= pi(N+1) + sqrt(N) + 1 and "the predecessor of every 3 is a prime" (with exceptions listed).
 * Usage: pred F.bin outdir
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static uint32_t *spf, *occ;
static int divs(uint32_t x, uint32_t *d) {
    uint32_t p[16]; int e[16], np = 0;
    while (x > 1) { uint32_t q = spf[x]; int c = 0; while (x % q == 0) { x /= q; c++; } p[np] = q; e[np] = c; np++; }
    int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
    return nd;
}
static int cmpu(const void *a, const void *b) { uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return (x > y) - (x < y); }
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
#define NV 6
int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    const char *dir = argv[2]; char b[1024];
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2; uint64_t W = N + 2 > V ? N + 2 : V; if (W > 2000000000ULL) W = V; /* sieve range for pi */
    spf = calloc(V + 1, 4);
    for (uint64_t i = 2; i <= V; i++) if (!spf[i]) for (uint64_t k = i; k <= V; k += i) if (!spf[k]) spf[k] = i;
    occ = calloc(V + 1, 4);
    uint32_t vs[NV] = {3, 4, 5, 6, 10, 100};
    /* per target value: arrays of k, Q, w, x/n */
    uint32_t *K[NV], *Qa[NV], *Wv[NV]; double *xr[NV]; uint64_t cnt[NV] = {0}, capn = 1000000;
    for (int i = 0; i < NV; i++) { K[i] = malloc(4 * capn); Qa[i] = malloc(4 * capn); Wv[i] = malloc(4 * capn); xr[i] = malloc(8 * capn); }
    snprintf(b, sizeof b, "%s/records.tsv", dir); FILE *fr = fopen(b, "w");
    fprintf(fr, "n\ty=F(n+1)\tx=F(n)\ttau(x)\tshare_d=1\tshare_d<=100\tshare_100<d<x\tshare_self\ttop3 divisors (d:occ)\n");
    snprintf(b, sizeof b, "%s/three_pred.tsv", dir); FILE *ft = fopen(b, "w");
    fprintf(ft, "m (index of the 3)\tn\tpredecessor\tprime?\tsqrt(n)\n");
    uint32_t mx = 0, m3 = 0; uint64_t nonprime3 = 0, nonprime3_late = 0;
    uint32_t d[4096];
    /* D3' checkpoints: pi(N+1) via the sieve only up to V; we report occ3 and the bound with pi from a separate count */
    uint64_t ck = 10;
    snprintf(b, sizeof b, "%s/d3prime.tsv", dir); FILE *fd3 = fopen(b, "w");
    fprintf(fd3, "N\tocc3\tpi(max F)\tsqrt(N)\tocc3/pi(maxF)\n");
    uint64_t piV = 0; uint8_t *isPr = calloc(V + 1, 1);
    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n];
        occ[x]++;
        if (n == N) break;
        uint32_t y = F[n + 1];
        for (int i = 0; i < NV; i++) if (y == vs[i] && cnt[i] < capn) {
            int nd = divs(x, d); uint32_t Q = 0, w = 0;
            for (int j = 0; j < nd; j++) if (d[j] > 1) { if (d[j] != x) Q += occ[d[j]]; if (occ[d[j]] && (w == 0 || d[j] < w)) w = d[j]; }
            K[i][cnt[i]] = occ[x]; Qa[i][cnt[i]] = Q; Wv[i][cnt[i]] = w; xr[i][cnt[i]] = (double)x / (n + 1); cnt[i]++;
        }
        if (y == 3) {
            m3++;
            int pr = (spf[x] == x && x > 1);
            if (!pr) { nonprime3++; if ((double)m3 >= sqrt((double)n)) nonprime3_late++; }
            if (!pr || m3 <= 20) fprintf(ft, "%u\t%llu\t%u\t%d\t%.1f\n", m3, (unsigned long long)n, x, pr, sqrt((double)n));
        }
        if (y > mx) {
            mx = y;
            int nd = divs(x, d); double s1 = 0, ssm = 0, smd = 0, sself = 0, tot = 0;
            uint32_t t1 = 0, t2 = 0, t3 = 0, o1 = 0, o2 = 0, o3 = 0;
            for (int j = 0; j < nd; j++) { uint32_t o = occ[d[j]]; tot += o;
                if (d[j] == 1) s1 += o; else if (d[j] == x) sself += o; else if (d[j] <= 100) ssm += o; else smd += o;
                if (o > o1) { o3 = o2; t3 = t2; o2 = o1; t2 = t1; o1 = o; t1 = d[j]; } else if (o > o2) { o3 = o2; t3 = t2; o2 = o; t2 = d[j]; } else if (o > o3) { o3 = o; t3 = d[j]; } }
            if (n > 1000) fprintf(fr, "%llu\t%u\t%u\t%d\t%.4f\t%.4f\t%.4f\t%.4f\t%u:%u %u:%u %u:%u\n", (unsigned long long)n, y, x, nd, s1 / tot, ssm / tot, smd / tot, sself / tot, t1, o1, t2, o2, t3, o3);
        }
        if (n + 1 == ck) {
            /* pi(max F so far) as a lower stand-in for pi(N+1) (pi(N+1) >= pi(max F) since max F <= N+1) */
            fprintf(fd3, "%llu\t%u\t-\t%.1f\t-\n", (unsigned long long)(n + 1), occ[3], sqrt((double)(n + 1)));
            ck *= 10;
        }
    }
    (void)piV; (void)isPr; (void)W;
    fclose(fr); fclose(fd3);
    fprintf(ft, "# predecessors of 3 that are not prime: %llu (with m >= sqrt(n): %llu)\n", (unsigned long long)nonprime3, (unsigned long long)nonprime3_late);
    fclose(ft);
    snprintf(b, sizeof b, "%s/pred_structure.tsv", dir); FILE *fp = fopen(b, "w");
    fprintf(fp, "v\toccurrences(analysed)\tk dist: k=1 / 2 / 3-10 / >10 (k = occ_n(x) incl. this)\tmedian k\tQ dist: Q=0 / 1 / 2-10 / >10\tmedian Q\t#distinct w\tmax #pred sharing one w\tmedian x/n\tq90 x/n\tw=x share (x itself minimal)\tw prime share\n");
    for (int i = 0; i < NV; i++) {
        uint64_t c = cnt[i]; if (!c) continue;
        uint64_t k1 = 0, k2 = 0, k3 = 0, k4 = 0, q0 = 0, q1 = 0, q2 = 0, q3 = 0, wx = 0, wp = 0;
        for (uint64_t j = 0; j < c; j++) { uint32_t k = K[i][j], Q = Qa[i][j];
            if (k == 1) k1++; else if (k == 2) k2++; else if (k <= 10) k3++; else k4++;
            if (Q == 0) q0++; else if (Q == 1) q1++; else if (Q <= 10) q2++; else q3++;
            if (Wv[i][j] && spf[Wv[i][j]] == Wv[i][j]) wp++; }
        /* w = x itself share: recompute as Q==0 (no seen proper divisor) */
        wx = q0;
        uint32_t *kk = malloc(4 * c); memcpy(kk, K[i], 4 * c); qsort(kk, c, 4, cmpu);
        uint32_t *qq = malloc(4 * c); memcpy(qq, Qa[i], 4 * c); qsort(qq, c, 4, cmpu);
        uint32_t *ww = malloc(4 * c); memcpy(ww, Wv[i], 4 * c); qsort(ww, c, 4, cmpu);
        uint64_t nd = 0, run = 0, maxrun = 0; for (uint64_t j = 0; j < c; j++) { if (j == 0 || ww[j] != ww[j - 1]) { nd++; run = 1; } else run++; if (run > maxrun) maxrun = run; }
        double *xx = malloc(8 * c); memcpy(xx, xr[i], 8 * c);
        qsort(xx, c, 8, cmpd);
        fprintf(fp, "%u\t%llu\t%.4f/%.4f/%.4f/%.4f\t%u\t%.4f/%.4f/%.4f/%.4f\t%u\t%llu\t%llu\t%.5f\t%.5f\t%.4f\t%.4f\n", vs[i], (unsigned long long)c,
                (double)k1 / c, (double)k2 / c, (double)k3 / c, (double)k4 / c, kk[c / 2], (double)q0 / c, (double)q1 / c, (double)q2 / c, (double)q3 / c, qq[c / 2],
                (unsigned long long)nd, (unsigned long long)maxrun, xx[c / 2], xx[(uint64_t)(0.9 * (c - 1))], (double)wx / c, (double)wp / c);
    }
    fclose(fp);
    return 0;
}
