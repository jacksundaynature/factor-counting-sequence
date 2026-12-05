/* prv.c -- revisits of primes (after notes/04 §16.4).  Usage: prv F.bin outdir
 * (a) prime_age.tsv : at N = 1e6..1e9, for each seen prime q (first seen at t_q), revisits r = occ_N(q) - 1 binned by age
 *     A1 = ln(X_f(N)/X_f(t_q)), A2 = ln(N/t_q), A3 = ln(m3(N)/m3(t_q)) (bins of 0.25): count, mean, var, var/mean,
 *     P(r=0) vs exp(-mean), P(r=1) vs mean*exp(-mean).
 * (b) revisit_position.tsv : per decade, revisit landings on already-seen primes binned by x = q/X_f(n) (bins 0.1), split by
 *     predecessor type (atom = prime, 4 or 2*prime; bulk = other), with exposure = sum over sampled times of #seen primes with
 *     q/X_f in the bin (sampled every 4096 steps), giving an intensity per prime per step.
 * (c) G_k.tsv : T_k/T_1 (T_k = #primes seen >= k times) for k = 1..20 at N = 1e6..1e9, overall and for q < X_f(N),
 *     q in [X_f, 2X_f), q >= 2X_f.
 * (d) compensation.tsv : per decade: N/X_f at the end, revisit landings (all values) with rho >= 1 (fraction and count per step),
 *     prime revisit landings above X_f per step, and per step per seen prime above X_f.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static uint32_t V;
static int64_t *fen; /* Fenwick over values: seen primes */
static void fadd(uint32_t i) { for (; i <= V; i += i & -i) fen[i]++; }
static int64_t fsum(uint64_t i) { if (i > V) i = V; int64_t s = 0; for (; i > 0; i -= i & -i) s += fen[i]; return s; }

#define AB 40
#define XB 60
int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    const char *dir = argv[2]; char b[1024];
    V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    V += 2;
    uint8_t *comp = calloc(V + 1, 1); comp[0] = comp[1] = 1;
    for (uint64_t i = 2; i * i <= V; i++) if (!comp[i]) for (uint64_t k = i * i; k <= V; k += i) comp[k] = 1;
    uint32_t *occ = calloc(V + 1, 4), *tq = calloc(V + 1, 4), *xfq = calloc(V + 1, 4), *m3q = calloc(V + 1, 4);
    fen = calloc(V + 1, 8);
    snprintf(b, sizeof b, "%s/prime_age.tsv", dir); FILE *fa = fopen(b, "w");
    fprintf(fa, "N\tage_var\tbin_lo\tnum_primes\tmean_r\tvar_r\tvar/mean\tP(r=0)\texp(-mean)\tP(r=1)\tmean*exp(-mean)\n");
    snprintf(b, sizeof b, "%s/G_k.tsv", dir); FILE *fg = fopen(b, "w");
    fprintf(fg, "N\tset\tT_1\tG_2..G_20 (T_k/T_1)\n");
    snprintf(b, sizeof b, "%s/revisit_position.tsv", dir); FILE *fp = fopen(b, "w");
    fprintf(fp, "decade_lo\tx_bin_lo\tlandings_atom\tlandings_bulk\texposure(prime-steps)\tintensity_atom\tintensity_bulk\tintensity_total\n");
    snprintf(b, sizeof b, "%s/compensation.tsv", dir); FILE *fc = fopen(b, "w");
    fprintf(fc, "decade_lo\tdecade_hi\tN/X_f(end)\trevisits\tfrac_revisits_rho>=1\trevisits_rho>=1_per_step\tprime_revisits_above_Xf_per_step\tmean_#seen_primes_above_Xf\tper_prime_per_step\t(N/X_f)*frac_rev_rho>=1\n");
    uint32_t xf = 1, m3 = 0; uint8_t *seen = calloc(V + 1, 1);
    uint64_t snap = 1000000, dlo = 10, dhi = 100;
    static double land[2][XB + 1], expo[XB + 1];
    uint64_t rev = 0, rev_above = 0, prev_above = 0; double above_exp = 0; uint64_t nsamp = 0;
    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n];
        if (n >= 1) {
            /* landing of x at time n, relative to X_f(n-1) = xf (current) */
            if (seen[x]) {
                rev++; if (x >= xf) rev_above++;
                if (!comp[x]) {
                    uint32_t w = F[n - 1];
                    int atom = (!comp[w]) || w == 4 || (w % 2 == 0 && !comp[w / 2]);
                    int bi = (int)((double)x / xf / 0.1); if (bi > XB) bi = XB;
                    land[!atom][bi] += 1;
                    if (x >= xf) prev_above++;
                }
            }
        }
        if (!seen[x]) { seen[x] = 1; if (!comp[x]) { tq[x] = (uint32_t)n; xfq[x] = xf; m3q[x] = m3 + 1; fadd(x); } while (seen[xf]) xf++; }
        occ[x]++; if (x == 3) m3++;
        if ((n & 4095) == 0 && n >= dlo) {
            nsamp++;
            int64_t prevc = fsum((uint64_t)(0.0 * xf));
            for (int i = 0; i <= XB; i++) {
                uint64_t hi = (i == XB) ? V : (uint64_t)((i + 1) * 0.1 * xf);
                int64_t c = fsum(hi); expo[i] += 4096.0 * (c - prevc); prevc = c;
            }
            above_exp += (double)(fsum(V) - fsum(xf - 1));
        }
        if (n == dhi - 1 || n == N) {
            uint64_t len = n - dlo + 1;
            for (int i = 0; i <= XB; i++) if (expo[i] > 0 || land[0][i] + land[1][i] > 0)
                fprintf(fp, "%llu\t%.1f\t%.0f\t%.0f\t%.4g\t%.4g\t%.4g\t%.4g\n", (unsigned long long)dlo, i * 0.1, land[0][i], land[1][i], expo[i],
                        expo[i] ? land[0][i] / expo[i] : 0, expo[i] ? land[1][i] / expo[i] : 0, expo[i] ? (land[0][i] + land[1][i]) / expo[i] : 0);
            double ma = nsamp ? above_exp / nsamp : 0;
            fprintf(fc, "%llu\t%llu\t%.1f\t%llu\t%.4f\t%.4g\t%.4g\t%.1f\t%.4g\t%.3f\n", (unsigned long long)dlo, (unsigned long long)(n + 1), (double)(n + 1) / xf,
                    (unsigned long long)rev, rev ? (double)rev_above / rev : 0, (double)rev_above / len, (double)prev_above / len, ma, ma ? (double)prev_above / len / ma : 0,
                    (double)(n + 1) / xf * (rev ? (double)rev_above / rev : 0));
            memset(land, 0, sizeof land); memset(expo, 0, sizeof expo); rev = rev_above = prev_above = 0; above_exp = 0; nsamp = 0;
            dlo = dhi; dhi *= 10;
        }
        if (n == snap) {
            /* (a) */
            const char *nm[3] = {"ln(Xf(N)/Xf(t))", "ln(N/t)", "ln(m3(N)/m3(t))"};
            for (int a = 0; a < 3; a++) {
                static double cnt[AB + 1], s1[AB + 1], s2[AB + 1], z0[AB + 1], z1[AB + 1];
                memset(cnt, 0, sizeof cnt); memset(s1, 0, sizeof s1); memset(s2, 0, sizeof s2); memset(z0, 0, sizeof z0); memset(z1, 0, sizeof z1);
                for (uint32_t q = 2; q <= V; q++) if (!comp[q] && occ[q]) {
                    double age = a == 0 ? log((double)xf / xfq[q]) : a == 1 ? log((double)n / (tq[q] ? tq[q] : 1)) : log((double)m3 / m3q[q]);
                    if (age < 0) age = 0;
                    int bi = (int)(age / 0.25); if (bi > AB) bi = AB;
                    double r = occ[q] - 1; cnt[bi]++; s1[bi] += r; s2[bi] += r * r; if (r == 0) z0[bi]++; if (r == 1) z1[bi]++;
                }
                for (int i = 0; i <= AB; i++) if (cnt[i] >= 20) {
                    double mu = s1[i] / cnt[i], var = s2[i] / cnt[i] - mu * mu;
                    fprintf(fa, "%llu\t%s\t%.2f\t%.0f\t%.4f\t%.4f\t%.3f\t%.4f\t%.4f\t%.4f\t%.4f\n", (unsigned long long)n, nm[a], i * 0.25, cnt[i], mu, var, mu > 0 ? var / mu : 0,
                            z0[i] / cnt[i], exp(-mu), z1[i] / cnt[i], mu * exp(-mu));
                }
            }
            /* (c) */
            for (int set = 0; set < 4; set++) {
                uint64_t T[21] = {0};
                for (uint32_t q = 2; q <= V; q++) if (!comp[q] && occ[q]) {
                    int in = set == 0 || (set == 1 && q < xf) || (set == 2 && q >= xf && q < 2ULL * xf) || (set == 3 && q >= 2ULL * xf);
                    if (!in) continue;
                    for (int k = 1; k <= 20 && k <= (int)occ[q]; k++) T[k]++;
                }
                const char *sn[4] = {"all", "q<Xf", "Xf<=q<2Xf", "q>=2Xf"};
                fprintf(fg, "%llu\t%s\t%llu", (unsigned long long)n, sn[set], (unsigned long long)T[1]);
                for (int k = 2; k <= 20; k++) fprintf(fg, "\t%.4f", T[1] ? (double)T[k] / T[1] : 0);
                fprintf(fg, "\n");
            }
            snap *= 10;
        }
    }
    fclose(fa); fclose(fg); fclose(fp); fclose(fc);
    return 0;
}
