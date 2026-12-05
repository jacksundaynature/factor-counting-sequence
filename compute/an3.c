/* an3.c -- low-memory single-pass measurements (replaces an2.py, which needed ~20 GB at N=1e9).
 * Usage: an3 F.bin outdir
 * Tables: primes_by_decade.tsv, gap3_stats.tsv, mult_ratio.tsv, mult_shape.tsv, prime_mult_dist.tsv,
 *         small_value_sources.tsv, cascade.tsv, cascade_examples.tsv, newprime_size.tsv
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static FILE *op(const char *dir, const char *name) {
    char b[1024]; snprintf(b, sizeof b, "%s/%s", dir, name);
    FILE *f = fopen(b, "w"); if (!f) { perror(b); exit(1); } return f;
}
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
static double qt(double *a, uint64_t n, double q) { return a[(uint64_t)(q * (n - 1))]; }

int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    const char *dir = argv[2];
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2;
    uint8_t *comp = calloc(V + 1, 1); comp[0] = comp[1] = 1;
    for (uint64_t i = 2; i * i <= V; i++) if (!comp[i]) for (uint64_t k = i * i; k <= V; k += i) comp[k] = 1;
    uint32_t *occ = calloc(V + 1, 4);

    /* 1. primes by decade */
    FILE *fp = op(dir, "primes_by_decade.tsv");
    fprintf(fp, "lo\thi\tmean_F\tfrac_prime_terms\tmean_1/logF\tprime_terms\tnew_primes\tnew_primes_per_step\tnew/prime_terms\n");
    uint64_t dlo = 10, dhi = 100; double dsum = 0, dinvlog = 0; uint64_t dpr = 0, dnew = 0;
    /* 2. gap3 windows */
    uint64_t gw[4] = {1000000, 10000000, 100000000, 500000000};
    double *gaps = malloc(sizeof(double) * 2000000); uint64_t ng = 0; int gwi = 0; uint64_t last3 = 0;
    FILE *fg = op(dir, "gap3_stats.tsv");
    fprintf(fg, "lo\thi\tnum_gaps\tmean_gap\tCV(exp:1)\tmedian/mean(exp:0.693)\tq90/mean(exp:2.303)\tq99/mean(exp:4.605)\tq999/mean(exp:6.908)\tmax/mean\tlog(#gaps)\tfrac_gap<=3\n");
    /* 3/4. multiplicity snapshots */
    FILE *fr = op(dir, "mult_ratio.tsv"), *fs = op(dir, "mult_shape.tsv");
    int vl[] = {3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 20, 30, 50, 100, 200, 500, 1000, 2000, 5000, 10000, 100000};
    int nvl = sizeof vl / sizeof vl[0];
    double rat[8][32]; uint64_t snaps[8]; int ns = 0;
    fprintf(fs, "N\tm(3)\tbeta_fit_v10..1000\tfirst_v_with_m<m3/2\tfirst_v_with_m<m3/10\tfirst_v_with_m<m3/100\tsum_{q prime} m(q)/N\n");
    /* 6. small value sources */
    uint64_t src[101][3]; memset(src, 0, sizeof src); /* [j][0 prime pred,1 pred==4, 2 other composite] */
    /* 7. cascade */
    uint64_t c_events = 0, c_next3 = 0, c_k3 = 0, c3count = 0;
    FILE *fx = op(dir, "cascade_examples.tsv"); fprintf(fx, "t\tF(t)=new prime p\tF(t+1)\tF(t+2)\tF(t+3)\tF(t+4)\tF(t+5)\tF(t+6)\tF(t+7)\n");
    /* 8. new prime size */
    FILE *fn = op(dir, "newprime_size.tsv");
    fprintf(fn, "window_lo\tnum_new_primes\tmedian(p/mean_so_far)\tq10\tq90\tmedian(p/running_max)\tmedian(pred/mean_so_far)\tfrac_pred_prime\tfrac_p>first_missing\n");
    uint64_t nw[5] = {100000, 1000000, 10000000, 100000000, 500000000}; int nwi = 0;
    double *ra = malloc(sizeof(double) * 2000000), *rb = malloc(sizeof(double) * 2000000), *rc = malloc(sizeof(double) * 2000000);
    uint64_t nr = 0, npredp = 0, nabove = 0;
    double tot = 0; uint32_t mx = 0, fm = 1;
    uint8_t *seen = calloc(V + 1, 1);

    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n];
        int isnew = !seen[x];
        if (isnew) { seen[x] = 1; while (seen[fm]) fm++; }
        occ[x]++;
        if (n >= 1 && x <= 100) { uint32_t p = F[n - 1]; src[x][!comp[p] ? 0 : (p == 4 ? 1 : 2)]++; }
        /* new prime events */
        if (isnew && !comp[x] && n >= 1000 && n + 8 <= N) {
            c_events++;
            if (F[n + 1] == 3) c_next3++;
            if (F[n + 2] == c3count + 1 + 2) c_k3++; /* the 3 at n+1 will be occurrence number c3count+1 */
            if (c_events % 20000 == 1) { fprintf(fx, "%llu", (unsigned long long)n); for (int i = 0; i < 8; i++) fprintf(fx, "\t%u", F[n + i]); fprintf(fx, "\n"); }
        }
        if (isnew && !comp[x] && n > 10 && nwi < 5 && n >= nw[nwi]) {
            double ms = tot / n;
            if (nr < 2000000) { ra[nr] = x / ms; rb[nr] = (double)x / (mx > x ? mx : x); rc[nr] = F[n - 1] / ms; nr++; }
            if (!comp[F[n - 1]]) npredp++;
            if (x > fm) nabove++;
        }
        if (nwi < 5 && n == 2 * nw[nwi] - 1) {
            if (nr) {
                qsort(ra, nr, 8, cmpd); qsort(rb, nr, 8, cmpd); qsort(rc, nr, 8, cmpd);
                fprintf(fn, "%llu\t%llu\t%.3f\t%.3f\t%.3f\t%.4f\t%.3f\t%.4f\t%.4f\n", (unsigned long long)nw[nwi], (unsigned long long)nr, qt(ra, nr, .5), qt(ra, nr, .1),
                        qt(ra, nr, .9), qt(rb, nr, .5), qt(rc, nr, .5), (double)npredp / nr, (double)nabove / nr);
            }
            nr = npredp = nabove = 0; nwi++;
        }
        tot += x; if (x > mx) mx = x;
        if (x == 3) {
            c3count++;
            if (gwi < 4 && n >= gw[gwi] && last3 >= gw[gwi]) gaps[ng++] = (double)(n - last3);
            last3 = n;
        }
        if (gwi < 4 && n == 2 * gw[gwi] - 1) {
            if (2 * gw[gwi] - 1 <= N && ng > 10) {
                double mu = 0, s2 = 0; uint64_t le3 = 0;
                for (uint64_t i = 0; i < ng; i++) { mu += gaps[i]; if (gaps[i] <= 3) le3++; }
                mu /= ng; for (uint64_t i = 0; i < ng; i++) s2 += (gaps[i] - mu) * (gaps[i] - mu);
                qsort(gaps, ng, 8, cmpd);
                fprintf(fg, "%llu\t%llu\t%llu\t%.1f\t%.3f\t%.3f\t%.3f\t%.3f\t%.3f\t%.2f\t%.2f\t%.4f\n", (unsigned long long)gw[gwi], (unsigned long long)(2 * gw[gwi]),
                        (unsigned long long)ng, mu, sqrt(s2 / ng) / mu, qt(gaps, ng, .5) / mu, qt(gaps, ng, .9) / mu, qt(gaps, ng, .99) / mu, qt(gaps, ng, .999) / mu,
                        gaps[ng - 1] / mu, log((double)ng), (double)le3 / ng);
            }
            ng = 0; gwi++;
        }
        if (n >= dlo) {
            dsum += x; dinvlog += 1.0 / log(x < 3 ? 3 : x); if (!comp[x]) { dpr++; if (isnew) dnew++; }
            if (n == dhi - 1 || n == N) {
                uint64_t c = n - dlo + 1;
                fprintf(fp, "%llu\t%llu\t%.1f\t%.4f\t%.4f\t%llu\t%llu\t%.3e\t%.4f\n", (unsigned long long)dlo, (unsigned long long)(n + 1), dsum / c, (double)dpr / c,
                        dinvlog / c, (unsigned long long)dpr, (unsigned long long)dnew, (double)dnew / c, dpr ? (double)dnew / dpr : 0.0);
                dsum = dinvlog = 0; dpr = dnew = 0; dlo = dhi; dhi *= 10;
            }
        }
        /* snapshots at 10^k */
        uint64_t p10 = 1; while (p10 * 10 <= n + 0) p10 *= 10;
        if (n >= 100000 && n == p10 && ns < 8) {
            for (int i = 0; i < nvl; i++) rat[ns][i] = (double)occ[vl[i]] / occ[3];
            snaps[ns] = n;
            /* beta fit on v in [10,1000] (least squares in log-log, skipping zeros) */
            double sx = 0, sy = 0, sxx = 0, sxy = 0; int k = 0;
            for (int v = 10; v <= 1000; v++) if (occ[v]) { double a = log(v), b = log(occ[v]); sx += a; sy += b; sxx += a * a; sxy += a * b; k++; }
            double beta = -(k * sxy - sx * sy) / (k * sxx - sx * sx);
            uint32_t h2 = 0, h10 = 0, h100 = 0;
            for (uint32_t v = 3; v <= V; v++) { if (!h2 && occ[v] * 2 < occ[3]) h2 = v; if (!h10 && occ[v] * 10 < occ[3]) h10 = v; if (!h100 && occ[v] * 100 < occ[3]) { h100 = v; break; } }
            double sp = 0; for (uint32_t v = 2; v <= V; v++) if (!comp[v]) sp += occ[v];
            fprintf(fs, "%llu\t%u\t%.3f\t%u\t%u\t%u\t%.4f\n", (unsigned long long)n, occ[3], beta, h2, h10, h100, sp / (n + 1));
            ns++;
        }
    }
    fprintf(fr, "v"); for (int s = 0; s < ns; s++) fprintf(fr, "\tm(v)/m(3)@%llu", (unsigned long long)snaps[s]); fprintf(fr, "\n");
    for (int i = 0; i < nvl; i++) { fprintf(fr, "%d", vl[i]); for (int s = 0; s < ns; s++) fprintf(fr, "\t%.4f", rat[s][i]); fprintf(fr, "\n"); }
    /* 5. prime multiplicity distribution vs m(k+2) */
    FILE *fq = op(dir, "prime_mult_dist.tsv");
    fprintf(fq, "k\t#primes_q_with_m(q)>=k\tm(k+2)\tratio\n");
    uint64_t ks[] = {1, 2, 3, 4, 5, 10, 20, 50, 100, 1000, 10000, 100000};
    for (int i = 0; i < 12; i++) {
        uint64_t k = ks[i], c = 0;
        for (uint32_t v = 2; v <= V; v++) if (!comp[v] && occ[v] >= k) c++;
        if (k + 2 <= V) fprintf(fq, "%llu\t%llu\t%u\t%.4f\n", (unsigned long long)k, (unsigned long long)c, occ[k + 2], occ[k + 2] ? (double)c / occ[k + 2] : 0);
    }
    FILE *fv = op(dir, "small_value_sources.tsv");
    fprintf(fv, "j\tm(j)\tfrac_pred_prime\tfrac_pred_4\tfrac_pred_other_composite\n");
    int js[] = {3, 4, 5, 6, 7, 8, 10, 12, 20, 50, 100};
    for (int i = 0; i < 11; i++) { int j = js[i]; double t = src[j][0] + src[j][1] + src[j][2]; fprintf(fv, "%d\t%.0f\t%.4f\t%.4f\t%.4f\n", j, t, src[j][0] / t, src[j][1] / t, src[j][2] / t); }
    FILE *fc = op(dir, "cascade.tsv");
    fprintf(fc, "new_prime_events(n>=1000)\tfrac_next_is_3\tfrac_next2_is_k+2(k=index of that 3)\n%llu\t%.6f\t%.6f\n", (unsigned long long)c_events, (double)c_next3 / c_events, (double)c_k3 / c_events);
    fclose(fp); fclose(fg); fclose(fr); fclose(fs); fclose(fq); fclose(fv); fclose(fc); fclose(fx); fclose(fn);
    return 0;
}
