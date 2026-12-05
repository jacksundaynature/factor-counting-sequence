/* dens.c -- the density lemma (notes/04 §23.2) in finite form, and the arithmetic facts of the closing step.
 * (c1) For every m <= Nmax with Omega(m) >= K and every k <= K: d = product of the k smallest prime factors of m (with multiplicity)
 *      satisfies d <= m^{k/Omega(m)} <= (Nmax+1)^{k/K}.  Exhaustive.
 * (c2) For random intervals I in [1, Nmax+1]: #{m in I : Omega(m) >= K} <= sum_{d <= (Nmax+1)^{k/K}, Omega(d) = k} (|I|/d + 1).
 * (d1) tau(x) <= 2^{Omega(x)} for all x <= Nmax.
 * (d2) V(K) = max{ 2 + tau(x) (2 J tau(x))^{Omega(x)} : x <= Nmax, Omega(x) < K } for J = 1, 10, against exp(K^2) scale.
 * Usage: dens Nmax
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t rs = 1234567;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
int main(int argc, char **argv) {
    uint64_t N = strtoull(argv[1], 0, 10);
    uint32_t *spf = calloc(N + 2, 4);
    for (uint64_t i = 2; i <= N + 1; i++) if (!spf[i]) for (uint64_t k = i; k <= N + 1; k += i) if (!spf[k]) spf[k] = i;
    uint8_t *Om = calloc(N + 2, 1); uint32_t *tau = calloc(N + 2, 4);
    tau[1] = 1;
    for (uint64_t x = 2; x <= N + 1; x++) { Om[x] = Om[x / spf[x]] + 1; uint64_t y = x; int e = 0; uint32_t p = spf[x]; while (y % p == 0) { y /= p; e++; } tau[x] = tau[y] * (e + 1); }
    int Ks[7] = {4, 6, 8, 10, 12, 16, 20};
    /* c1 */
    uint64_t viol1 = 0, checks1 = 0; double worst1 = 0;
    for (uint64_t m = 2; m <= N; m++) {
        int O = Om[m]; if (O < 4) continue;
        uint32_t f[64]; int nf = 0; uint64_t y = m; while (y > 1) { f[nf++] = spf[y]; y /= spf[y]; } /* nondecreasing order */
        for (int a = 0; a < 7; a++) {
            int K = Ks[a]; if (O < K) continue;
            double d = 1;
            for (int k = 1; k <= K; k++) {
                d *= f[k - 1]; checks1++;
                double b1 = pow((double)m, (double)k / O), b2 = pow((double)(N + 1), (double)k / K);
                if (d > b1 * (1 + 1e-12) || d > b2 * (1 + 1e-12)) viol1++;
                double r = d / b2; if (r > worst1) worst1 = r;
            }
        }
    }
    printf("c1: m <= %llu, K in {4,...,20}, all k <= K: %llu checks, violations %llu, max d/(N+1)^{k/K} = %.4f\n", (unsigned long long)N,
           (unsigned long long)checks1, (unsigned long long)viol1, worst1);
    /* c2 */
    printf("c2: K\tk\t|I|\t#intervals\tviolations\tmax LHS/RHS\tmean LHS\tmean RHS\n");
    uint64_t Ls[3] = {1000, 10000, 100000};
    for (int a = 0; a < 5; a++) {
        int K = Ks[a];
        for (int k = 1; k <= K / 2; k++) {
            double bd = pow((double)(N + 1), (double)k / K);
            /* list d <= bd with Omega(d) = k */
            uint32_t *ds = malloc(4 * ((uint64_t)bd + 2)); uint64_t nd = 0;
            for (uint64_t d = 2; d <= bd && d <= N + 1; d++) if (Om[d] == k) ds[nd++] = d;
            for (int li = 0; li < 3; li++) {
                uint64_t L = Ls[li], viol = 0; double worst = 0, sl = 0, sr = 0; int T = 200;
                for (int t = 0; t < T; t++) {
                    uint64_t s = 1 + rnd() % (N + 2 - L);
                    uint64_t lhs = 0; for (uint64_t m = s; m < s + L; m++) if (Om[m] >= K) lhs++;
                    double rhs = 0; for (uint64_t j = 0; j < nd; j++) rhs += (double)L / ds[j] + 1;
                    if (lhs > rhs) viol++;
                    if (rhs > 0 && lhs / rhs > worst) worst = lhs / rhs;
                    sl += lhs; sr += rhs;
                }
                printf("c2: %d\t%d\t%llu\t%d\t%llu\t%.4f\t%.1f\t%.1f\n", K, k, (unsigned long long)L, T, (unsigned long long)viol, worst, sl / T, sr / T);
            }
            free(ds);
        }
    }
    /* d1, d2 */
    uint64_t v1 = 0; for (uint64_t x = 1; x <= N; x++) if ((uint64_t)tau[x] > (1ULL << Om[x])) v1++;
    printf("d1: tau(x) <= 2^Omega(x) for x <= %llu: violations %llu\n", (unsigned long long)N, (unsigned long long)v1);
    printf("d2: K\tJ\tlog2 V(K) over x<=N\targmax x\tlog2 of squarefree extremal 2+2^{K-1}(2J 2^{K-1})^{K-1}\tK^2\n");
    for (int K = 2; K <= 24; K += 2) for (int J = 1; J <= 10; J += 9) {
        double best = 0; uint64_t arg = 0;
        for (uint64_t x = 1; x <= N; x++) if (Om[x] < K) { double v = log2(tau[x]) + Om[x] * log2(2.0 * J * tau[x]); if (v > best) { best = v; arg = x; } }
        double sf = (K - 1) + (K - 1) * (log2(2.0 * J) + (K - 1));
        printf("d2: %d\t%d\t%.2f\t%llu\t%.2f\t%d\n", K, J, best, (unsigned long long)arg, sf, K * K);
    }
    return 0;
}
