/* req.c -- theorist requests R1-R5 (an internal request list) and composite sources of small j by decade.
 * Usage: req F.bin outdir
 * Snapshots at N = 1e6, 1e7, 1e8, 1e9 (those <= length):
 *   R1 towers.tsv      : m_N(v), M_N(v)=sum_{d|v} m_N(d) for v = 2^a 3^b, 5^a (v <= max)
 *   R2 NW.tsv          : N_N(W) = #{n<=N : F(n) <= W}, log-spaced W
 *   R3 density.tsv     : V_N(X) = #{distinct values <= X}/X, plus even/odd split on dyadic ranges [X/2, X)
 *   R4 omega.tsv       : Omega(F(n)) over [N/2, N]: mean, max, share Omega<=2, share tau<=8
 * Whole run:
 *   R5 tower_runs.tsv  : for v = 2^a 3^b <= 10^6: #successor increments, #=1, max run, and for increments > 1
 *                        the total number of in-between occurrences of each proper divisor (top divisors)
 *   sources_by_decade.tsv : for j = 4..30, predecessors by type (prime, 4, 2q, p^2, pq odd, other) per decade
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
static int factor(uint32_t x, uint32_t *p, int *e) { int np = 0; while (x > 1) { uint32_t q = spf[x]; int c = 0; while (x % q == 0) { x /= q; c++; } p[np] = q; e[np] = c; np++; } return np; }
static int divisors(uint32_t x, uint32_t *d) { uint32_t p[16]; int e[16]; int np = factor(x, p, e); int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } } return nd; }
static int type_of(uint32_t w) { /* 0 prime, 1 four, 2 2q, 3 p^2, 4 pq odd, 5 other */
    if (w == 4) return 1; uint32_t p[16]; int e[16]; int np = factor(w, p, e);
    if (np == 1 && e[0] == 1) return 0;
    if (np == 1 && e[0] == 2) return 3;
    if (np == 2 && e[0] == 1 && e[1] == 1) return p[0] == 2 ? 2 : 4;
    return 5; }

#define MAXT 400
int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    const char *dir = argv[2]; char b[1024];
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2;
    spf = calloc(V + 1, 4);
    for (uint64_t i = 2; i <= V; i++) if (!spf[i]) for (uint64_t k = i; k <= V; k += i) if (!spf[k]) spf[k] = i;
    uint32_t *occ = calloc(V + 1, 4);
    /* tower list for R5 */
    uint32_t tv[MAXT]; int nt = 0;
    for (uint64_t a = 1; a <= 1000000; a *= 2) for (uint64_t c = a; c <= 1000000; c *= 3) if (c >= 4) tv[nt++] = (uint32_t)c;
    int *tidx = malloc(sizeof(int) * (V + 1)); for (uint32_t v = 0; v <= V; v++) tidx[v] = -1; for (int i = 0; i < nt; i++) tidx[tv[i]] = i;
    uint32_t tlast[MAXT] = {0}, trun[MAXT] = {0}, tmaxrun[MAXT] = {0}; uint64_t tinc[MAXT] = {0}, tinc1[MAXT] = {0};
    uint32_t tsnap[MAXT][128]; uint64_t tbetw[MAXT][128]; uint32_t tdiv[MAXT][128]; int tnd[MAXT];
    memset(tbetw, 0, sizeof tbetw);
    for (int i = 0; i < nt; i++) tnd[i] = divisors(tv[i], tdiv[i]);
    /* sources by decade */
    snprintf(b, sizeof b, "%s/sources_by_decade.tsv", dir); FILE *fs = fopen(b, "w");
    fprintf(fs, "decade_lo\tj\tprime\tfour\t2q\tp^2\tpq_odd\tother\n");
    static uint64_t src[31][6];
    uint64_t dlo = 10, dhi = 100;
    FILE *f1, *f2, *f3, *f4;
    snprintf(b, sizeof b, "%s/towers.tsv", dir); f1 = fopen(b, "w"); fprintf(f1, "N\tv\tform\tm_N(v)\tM_N(v)=sum_{d|v}m(d)\n");
    snprintf(b, sizeof b, "%s/NW.tsv", dir); f2 = fopen(b, "w"); fprintf(f2, "N\tW\tN_N(W)\tN_N(W)/N\n");
    snprintf(b, sizeof b, "%s/density.tsv", dir); f3 = fopen(b, "w"); fprintf(f3, "N\tX\tV_N(X)=distinct<=X/X\tdens_[X/2,X)\tdens_even_[X/2,X)\tdens_odd_[X/2,X)\n");
    snprintf(b, sizeof b, "%s/omega.tsv", dir); f4 = fopen(b, "w"); fprintf(f4, "N\tmean_Omega_[N/2,N]\tmax_Omega\tshare_Omega<=2\tshare_tau<=8\tmean_omega\n");
    uint64_t snap = 1000000;
    double om_s = 0, om2_s = 0; uint64_t om_le2 = 0, tau8 = 0, omc = 0; int om_max = 0;
    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n];
        if (n >= 1) {
            uint32_t w = F[n - 1];
            if (x >= 4 && x <= 30) src[x][type_of(w)]++;
            int ti = (w <= V) ? tidx[w] : -1;
            if (ti >= 0) {
                if (tlast[ti]) {
                    uint32_t d = x - tlast[ti]; tinc[ti]++;
                    if (d == 1) { tinc1[ti]++; trun[ti]++; if (trun[ti] + 1 > tmaxrun[ti]) tmaxrun[ti] = trun[ti] + 1; }
                    else { trun[ti] = 0; for (int k = 0; k < tnd[ti]; k++) { uint32_t dv = tdiv[ti][k]; if (dv > 1 && dv < w) tbetw[ti][k] += occ[dv] - tsnap[ti][k]; } }
                }
                tlast[ti] = x;
                for (int k = 0; k < tnd[ti]; k++) tsnap[ti][k] = occ[tdiv[ti][k]];
            }
        }
        occ[x]++;
        if (2 * n >= snap) { uint32_t p[16]; int e[16]; int np = factor(x, p, e), Om = 0, tau = 1; for (int i = 0; i < np; i++) { Om += e[i]; tau *= e[i] + 1; }
            om_s += Om; om2_s += np; omc++; if (Om <= 2) om_le2++; if (tau <= 8) tau8++; if (Om > om_max) om_max = Om; }
        if (n == dhi - 1 || n == N) {
            for (int j = 4; j <= 30; j++) { fprintf(fs, "%llu\t%d", (unsigned long long)dlo, j); for (int t = 0; t < 6; t++) fprintf(fs, "\t%llu", (unsigned long long)src[j][t]); fprintf(fs, "\n"); }
            memset(src, 0, sizeof src); dlo = dhi; dhi *= 10;
        }
        if (n == snap) {
            uint32_t mx = 0; for (uint32_t v = V; v > 0; v--) if (occ[v]) { mx = v; break; }
            for (uint64_t a = 1; a <= mx; a *= 2) for (uint64_t c = a; c <= mx; c *= 3) if (c > 1) {
                uint32_t d[2048]; int nd = divisors((uint32_t)c, d); uint64_t M = 0; for (int k = 0; k < nd; k++) M += occ[d[k]];
                int ea = 0, eb = 0; uint64_t t = c; while (t % 2 == 0) { t /= 2; ea++; } while (t % 3 == 0) { t /= 3; eb++; }
                fprintf(f1, "%llu\t%llu\t2^%d*3^%d\t%u\t%llu\n", (unsigned long long)n, (unsigned long long)c, ea, eb, occ[c], (unsigned long long)M); }
            for (uint64_t c = 5, a = 1; c <= mx; c *= 5, a++) { uint32_t d[64]; int nd = divisors((uint32_t)c, d); uint64_t M = 0; for (int k = 0; k < nd; k++) M += occ[d[k]];
                fprintf(f1, "%llu\t%llu\t5^%llu\t%u\t%llu\n", (unsigned long long)n, (unsigned long long)c, (unsigned long long)a, occ[c], (unsigned long long)M); }
            /* R2 and R3 */
            uint64_t acc = 0, dist = 0; double W = 2; uint32_t v = 0;
            uint64_t de = 0, dod = 0, ce = 0, co = 0; uint32_t lo = 1;
            for (int i = 0; ; i++) {
                uint32_t Wi = (uint32_t)W; if (Wi > mx) Wi = mx;
                while (v < Wi) { v++; acc += occ[v]; if (occ[v]) dist++; if (v >= lo) { if (v % 2 == 0) { ce++; if (occ[v]) de++; } else { co++; if (occ[v]) dod++; } } }
                fprintf(f2, "%llu\t%u\t%llu\t%.6f\n", (unsigned long long)n, Wi, (unsigned long long)acc, (double)acc / (n + 1));
                fprintf(f3, "%llu\t%u\t%.5f\t%.5f\t%.5f\t%.5f\n", (unsigned long long)n, Wi, (double)dist / Wi, (double)(de + dod) / (ce + co), ce ? (double)de / ce : 0, co ? (double)dod / co : 0);
                de = dod = ce = co = 0; lo = Wi + 1;
                if (Wi >= mx) break;
                W *= 2;
            }
            fprintf(f4, "%llu\t%.4f\t%d\t%.4f\t%.4f\t%.4f\n", (unsigned long long)n, om_s / omc, om_max, (double)om_le2 / omc, (double)tau8 / omc, om2_s / omc);
            om_s = om2_s = 0; om_le2 = tau8 = omc = 0; om_max = 0;
            snap *= 10;
        }
    }
    snprintf(b, sizeof b, "%s/tower_runs.tsv", dir); FILE *f5 = fopen(b, "w");
    fprintf(f5, "v\tm(v)\tincrements\tincr==1\tmax_run\tbetween-occurrences of proper divisors over all gaps>1 (divisor:count, largest 6)\n");
    for (int i = 0; i < nt; i++) {
        uint32_t v = tv[i]; if (!occ[v]) continue;
        fprintf(f5, "%u\t%u\t%llu\t%llu\t%u\t", v, occ[v], (unsigned long long)tinc[i], (unsigned long long)tinc1[i], tmaxrun[i]);
        for (int r = 0; r < 6; r++) { int bk = -1; for (int k = 0; k < tnd[i]; k++) if (tbetw[i][k] && (bk < 0 || tbetw[i][k] > tbetw[i][bk])) bk = k; if (bk < 0) break;
            fprintf(f5, "%u:%llu ", tdiv[i][bk], (unsigned long long)tbetw[i][bk]); tbetw[i][bk] = 0; }
        fprintf(f5, "\n");
    }
    fclose(f1); fclose(f2); fclose(f3); fclose(f4); fclose(f5); fclose(fs);
    return 0;
}
