/* disc.c -- who discovers the primes .  Usage: disc F.bin outdir
 * For every step n -> n+1 classify: NP = F(n+1) is a new prime; ND = F(n+1) is a new composite (first occurrence);
 * BASE = every 64th step (baseline).  For the predecessor x = F(n) record x/M (M = m_n(3)), x/X_f(n), tau(x), Omega(x),
 * k = occ_n(x) (x's own occurrence index, counting the current one), and the split of the count c = F(n+1) into
 * small = sum_{d|x, d<=100} occ_n(d), medium = sum_{d|x, 100<d<x}, self = occ_n(x).
 * Output discoverers.tsv: per decade and class, quantiles and shares.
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
typedef struct { float xm, xf, sm, md, sf; uint16_t tau; uint8_t om; uint32_t k, x; } rec;
static int cmpf(const void *a, const void *b) { float x = *(const float *)a, y = *(const float *)b; return (x > y) - (x < y); }
static float qf(float *a, size_t n, double q) { return a[(size_t)(q * (n - 1))]; }

int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2;
    spf = calloc(V + 1, 4);
    for (uint64_t i = 2; i <= V; i++) if (!spf[i]) for (uint64_t k = i; k <= V; k += i) if (!spf[k]) spf[k] = i;
    occ = calloc(V + 1, 4);
    char b[1024]; snprintf(b, sizeof b, "%s/discoverers.tsv", argv[2]); FILE *f = fopen(b, "w");
    fprintf(f, "decade_lo\tclass\tcount\tmed_x/M\tq10\tq90\tmed_x/Xf\tmed_tau\tq90_tau\tmean_Omega\tfrac_k=1\tfrac_k=2\tfrac_k3-5\tfrac_k6-20\tfrac_k>20\tmed_k\tshare_small(d<=100)\tshare_medium\tshare_self\tfrac_x<=1000\n");
    size_t cap = 16000000; rec *R[3]; size_t nr[3] = {0}; for (int c = 0; c < 3; c++) R[c] = malloc(sizeof(rec) * cap);
    uint32_t m3 = 0, xf = 1; uint64_t dlo = 1000, dhi = 10000;
    float *tmp = malloc(sizeof(float) * cap);
    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n];
        occ[x]++; if (x == 3) m3++;
        while (occ[xf]) xf++;
        if (n == N) break;
        uint32_t y = F[n + 1];
        int cls = -1;
        if (occ[y] == 0) cls = (spf[y] == y) ? 0 : 1;
        if (n >= dlo) {
            int cl[2] = {cls, (n & 63) == 0 ? 2 : -1};
            for (int t = 0; t < 2; t++) if (cl[t] >= 0 && nr[cl[t]] < cap) {
                uint32_t p[16]; int e[16], np = 0, Om = 0, tau = 1; uint32_t z = x;
                while (z > 1) { uint32_t q = spf[z]; int c = 0; while (z % q == 0) { z /= q; c++; } p[np] = q; e[np] = c; np++; Om += c; tau *= c + 1; }
                uint32_t d[2048]; int nd = 1; d[0] = 1;
                for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
                double sm = 0, md = 0, sf = occ[x];
                for (int j = 0; j < nd; j++) { if (d[j] == x) continue; if (d[j] <= 100) sm += occ[d[j]]; else md += occ[d[j]]; }
                double tot = sm + md + sf;
                rec r = {(float)(x / (double)(m3 ? m3 : 1)), (float)(x / (double)xf), (float)(sm / tot), (float)(md / tot), (float)(sf / tot), (uint16_t)tau, (uint8_t)Om, occ[x], x};
                R[cl[t]][nr[cl[t]]++] = r;
            }
        }
        if (n == dhi - 1 || n == N - 1) {
            const char *nm[3] = {"new_prime", "new_composite", "baseline(all steps,1/64)"};
            for (int c = 0; c < 3; c++) {
                size_t m = nr[c]; if (m < 5) { nr[c] = 0; continue; }
                fprintf(f, "%llu\t%s\t%zu", (unsigned long long)dlo, nm[c], m);
                for (size_t i = 0; i < m; i++) tmp[i] = R[c][i].xm; qsort(tmp, m, 4, cmpf); fprintf(f, "\t%.3f\t%.3f\t%.3f", qf(tmp, m, .5), qf(tmp, m, .1), qf(tmp, m, .9));
                for (size_t i = 0; i < m; i++) tmp[i] = R[c][i].xf; qsort(tmp, m, 4, cmpf); fprintf(f, "\t%.4f", qf(tmp, m, .5));
                for (size_t i = 0; i < m; i++) tmp[i] = R[c][i].tau; qsort(tmp, m, 4, cmpf); fprintf(f, "\t%.0f\t%.0f", qf(tmp, m, .5), qf(tmp, m, .9));
                double om = 0, k1 = 0, k2 = 0, k35 = 0, k620 = 0, kb = 0, s = 0, me = 0, se = 0, sx = 0;
                for (size_t i = 0; i < m; i++) { rec *r = &R[c][i]; om += r->om; uint32_t k = r->k; if (k == 1) k1++; else if (k == 2) k2++; else if (k <= 5) k35++; else if (k <= 20) k620++; else kb++;
                    s += r->sm; me += r->md; se += r->sf; tmp[i] = k; if (r->x <= 1000) sx++; }
                qsort(tmp, m, 4, cmpf);
                fprintf(f, "\t%.2f\t%.4f\t%.4f\t%.4f\t%.4f\t%.4f\t%.0f\t%.4f\t%.4f\t%.4f\t%.4f\n", om / m, k1 / m, k2 / m, k35 / m, k620 / m, kb / m, qf(tmp, m, .5), s / m, me / m, se / m, sx / m);
                nr[c] = 0;
            }
            fflush(f); dlo = dhi; dhi *= 10;
        }
    }
    fclose(f);
    return 0;
}
