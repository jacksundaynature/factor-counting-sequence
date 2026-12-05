/* an.c -- sequential measurements on a stored run of fc (uint32 file F(0..N)).
 * Usage: an F.bin outdir
 * Writes TSV tables to outdir (see notes/02_data.md for the meaning of each column).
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

int main(int argc, char **argv) {
    if (argc < 3) return 1;
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t L = st.st_size / 4, N = L - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2;
    /* primality sieve up to V */
    uint8_t *comp = calloc(V + 1, 1); comp[0] = comp[1] = 1;
    for (uint64_t i = 2; i * i <= V; i++) if (!comp[i]) for (uint64_t k = i * i; k <= V; k += i) comp[k] = 1;
    uint32_t *pi = malloc((V + 1) * 4); { uint32_t c = 0; for (uint32_t i = 0; i <= V; i++) { if (!comp[i]) c++; pi[i] = c; } }
    uint32_t *occ = calloc(V + 1, 4), *lastsucc = calloc(V + 1, 4), *runlen = calloc(V + 1, 4);
    uint8_t *seen = calloc(V + 1, 1);
    const char *dir = argv[2];
    FILE *fck = op(dir, "checkpoints.tsv"), *fnp = op(dir, "newmin_events.tsv"), *fwin = op(dir, "window_min.tsv"),
         *fdec = op(dir, "decades.tsv"), *fmul = op(dir, "multiplicity.tsv"), *frun = op(dir, "freeze_runs.tsv"),
         *finc = op(dir, "succ_increments.tsv"), *fgap = op(dir, "gap3_records.tsv"), *flong = op(dir, "long_runs.tsv");
    fprintf(fck, "N\tfirst_missing\tmax\tdistinct_values\tcount3\tdistinct_primes_seen\tpi_max\tnewmin_events\tnewmin_prime\tnewmin_composite\tmax_gap3\tmean_F\n");
    fprintf(fnp, "n\tvalue\tis_prime\n");
    fprintf(fwin, "k\tN=2^k\tmin_F_on_[N,2N)\targmin\tmax_F_on_[N,2N)\n");
    fprintf(fdec, "decade_lo\tdecade_hi\tmean\tmedian\tmax\tfrac_le10\tfrac_le100\tfrac_le1000\tcount_le10\tcount_le100\n");
    fprintf(fgap, "n_end\tgap\n");
    fprintf(flong, "n_end\tv\trun_len\tfirst_succ_of_run\tocc_v_at_end\n");
    uint32_t firstmissing = 1, mx = 0, distinct = 0, dprimes = 0, nm = 0, nmp = 0, nmc = 0, last3 = 0, maxgap = 0;
    double sum = 0;
    /* checkpoints: 1,2,5 x 10^k and 10^k */
    uint64_t cks[64]; int nck = 0;
    for (uint64_t p = 10; p <= N; p *= 10) { cks[nck++] = p; if (2 * p <= N) cks[nck++] = 2 * p; if (5 * p <= N) cks[nck++] = 5 * p; }
    if (cks[nck - 1] != N) cks[nck++] = N;
    int ci = 0;
    /* multiplicity snapshots */
    uint64_t msnap[16]; int nms = 0; for (uint64_t p = 100000; p <= N; p *= 10) msnap[nms++] = p;
    uint32_t mtab[16][201]; int mi = 0;
    /* windows [2^k,2^{k+1}) */
    int wk = 0; uint64_t wlo = 1; uint32_t wmin = UINT32_MAX, wmax = 0; uint64_t warg = 0;
    /* decades */
    uint64_t dlo = 1, dhi = 10; uint32_t *hist = calloc(V + 1, 4); double dsum = 0; uint32_t dmax = 0; uint64_t c10 = 0, c100 = 0, c1000 = 0;
    /* successor increments histogram and freeze runs */
    uint64_t inc_hist[2][1001] = {{0}}, inc_big[2] = {0}, nonmono = 0, kth_viol = 0;
    uint64_t run_hist[2][1001] = {{0}}, run_big[2] = {0};
    uint32_t maxrun = 0;
    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n];
        /* successor bookkeeping for previous value */
        if (n >= 1) {
            uint32_t v = F[n - 1], s = x; /* s = successor of this occurrence of v; occ[v] already counts it */
            if (v > 1 && s < occ[v] + 2) kth_viol++; /* L3: k-th occurrence of v>1 is followed by a value >= k+2 */
            if (lastsucc[v]) {
                if (s <= lastsucc[v]) nonmono++;
                uint32_t d = s - lastsucc[v];
                int pc = comp[v] ? 1 : 0; /* 0: prime v (increments are always 1), 1: composite v */
                if (d <= 1000) inc_hist[pc][d]++; else inc_big[pc]++;
                if (d == 1) runlen[v]++;
                else {
                    uint32_t r = runlen[v] + 1; /* maximal run of successors with step 1, length in terms */
                    if (r <= 1000) run_hist[pc][r]++; else run_big[pc]++;
                    if (pc && r >= 20) fprintf(flong, "%llu\t%u\t%u\t%u\t%u\n", (unsigned long long)n, v, r, lastsucc[v] - r + 1, occ[v]);
                    runlen[v] = 0;
                }
                if (pc && runlen[v] + 1 > maxrun) maxrun = runlen[v] + 1;
            }
            lastsucc[v] = s;
        }
        occ[x]++;
        if (!seen[x]) {
            seen[x] = 1; distinct++;
            if (!comp[x]) dprimes++;
            while (seen[firstmissing]) firstmissing++;
        }
        if (x > mx) mx = x;
        sum += x;
        if (x == 3) { uint32_t g = (uint32_t)(n - last3); if (last3 && g > maxgap) { maxgap = g; fprintf(fgap, "%llu\t%u\n", (unsigned long long)n, g); } last3 = (uint32_t)n; }
        /* a 3 at n means F(n-1) was a first occurrence with no proper divisor >1 seen before */
        if (x == 3 && n >= 1) { uint32_t v = F[n - 1]; nm++; if (!comp[v]) nmp++; else nmc++; fprintf(fnp, "%llu\t%u\t%d\n", (unsigned long long)(n - 1), v, !comp[v]); }
        /* window */
        if (n >= wlo) {
            if (x < wmin) { wmin = x; warg = n; }
            if (x > wmax) wmax = x;
            if (n == 2 * wlo - 1 || n == N) { fprintf(fwin, "%d\t%llu\t%u\t%llu\t%u\n", wk, (unsigned long long)wlo, wmin, (unsigned long long)warg, wmax); wk++; wlo *= 2; wmin = UINT32_MAX; wmax = 0; }
        }
        /* decade */
        if (n >= dlo) {
            hist[x]++; dsum += x; if (x > dmax) dmax = x; if (x <= 10) c10++; if (x <= 100) c100++; if (x <= 1000) c1000++;
            if (n == dhi - 1 || n == N) {
                uint64_t cnt = n - dlo + 1, acc = 0; uint32_t med = 0;
                for (uint32_t v = 0; v <= V; v++) { acc += hist[v]; if (acc * 2 >= cnt) { med = v; break; } }
                fprintf(fdec, "%llu\t%llu\t%.1f\t%u\t%u\t%.3g\t%.3g\t%.3g\t%llu\t%llu\n", (unsigned long long)dlo, (unsigned long long)(n + 1), dsum / cnt, med, dmax,
                        (double)c10 / cnt, (double)c100 / cnt, (double)c1000 / cnt, (unsigned long long)c10, (unsigned long long)c100);
                memset(hist, 0, (V + 1) * 4); dsum = 0; dmax = 0; c10 = c100 = c1000 = 0; dlo = dhi; dhi *= 10;
            }
        }
        if (ci < nck && n == cks[ci]) {
            fprintf(fck, "%llu\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%.2f\n", (unsigned long long)n, firstmissing, mx, distinct, occ[3], dprimes, pi[mx], nm, nmp, nmc, maxgap, sum / (n + 1));
            ci++;
        }
        if (mi < nms && n == msnap[mi]) { for (int v = 0; v <= 200; v++) mtab[mi][v] = occ[v]; mi++; }
    }
    fprintf(fmul, "v");
    for (int i = 0; i < nms; i++) fprintf(fmul, "\tm_%llu", (unsigned long long)msnap[i]);
    fprintf(fmul, "\n");
    for (int v = 1; v <= 200; v++) { fprintf(fmul, "%d", v); for (int i = 0; i < nms; i++) fprintf(fmul, "\t%u", mtab[i][v]); fprintf(fmul, "\n"); }
    fprintf(finc, "increment\tcount_prime_v\tcount_composite_v\n"); for (int d = 0; d <= 1000; d++) if (inc_hist[0][d] || inc_hist[1][d]) fprintf(finc, "%d\t%llu\t%llu\n", d, (unsigned long long)inc_hist[0][d], (unsigned long long)inc_hist[1][d]);
    fprintf(finc, ">1000\t%llu\t%llu\n", (unsigned long long)inc_big[0], (unsigned long long)inc_big[1]);
    fprintf(frun, "run_len\tcount_composite_v\n"); for (int d = 1; d <= 1000; d++) if (run_hist[1][d]) fprintf(frun, "%d\t%llu\n", d, (unsigned long long)run_hist[1][d]);
    fprintf(frun, ">1000\t%llu\n", (unsigned long long)run_big[1]);
    printf("N=%llu nonmonotone_successors=%llu kth_violations=%llu max_composite_run=%u\n", (unsigned long long)N, (unsigned long long)nonmono, (unsigned long long)kth_viol, maxrun);
    fclose(fck); fclose(fnp); fclose(fwin); fclose(fdec); fclose(fmul); fclose(frun); fclose(finc); fclose(fgap); fclose(flong);
    return 0;
}
