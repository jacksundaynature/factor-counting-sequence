/* omwin.c -- Lemma 23.2 shape: over [1, Nmax], the maximum (and mean) fraction of m with Omega(m) >= K in intervals of length L,
 * K in {6,8,10,12}, L in {1e3,1e4}, by a segmented Omega sieve.  Usage: omwin Nmax  (prints TSV; also the maximum per decade of m) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
int main(int argc, char **argv) {
    uint64_t Nmax = strtoull(argv[1], 0, 10), B = 1 << 24;
    uint64_t sq = (uint64_t)sqrt((double)Nmax) + 2;
    uint8_t *cp = calloc(sq + 1, 1); uint32_t *pr = malloc(4 * sq); int np = 0;
    for (uint64_t i = 2; i <= sq; i++) if (!cp[i]) { pr[np++] = i; for (uint64_t k = i * i; k <= sq; k += i) cp[k] = 1; }
    int Ks[4] = {6, 8, 10, 12}; uint64_t Ls[2] = {1000, 10000};
    /* sliding counts need the last L indicator values: keep ring buffers */
    uint8_t *ring[4][2]; uint32_t cnt[4][2] = {{0}}, mx[4][2] = {{0}}; uint64_t tot[4] = {0};
    uint64_t mxpos[4][2] = {{0}};
    for (int a = 0; a < 4; a++) for (int c = 0; c < 2; c++) ring[a][c] = calloc(Ls[c], 1);
    uint32_t *res = malloc(4 * B); uint8_t *om = malloc(B);
    printf("decade_hi\tK\tL\tmax_frac_in_window_so_far\tat_window_end\tglobal_density_so_far\n");
    uint64_t nextd = 1000000;
    for (uint64_t lo = 1; lo <= Nmax; lo += B) {
        uint64_t hi = lo + B; if (hi > Nmax + 1) hi = Nmax + 1; uint64_t n = hi - lo;
        for (uint64_t i = 0; i < n; i++) { res[i] = (uint32_t)(lo + i); om[i] = 0; }
        for (int j = 0; j < np; j++) {
            uint64_t p = pr[j]; if (p * p > hi) break;
            for (uint64_t pk = p; pk < hi; pk *= p) {
                uint64_t st = ((lo + pk - 1) / pk) * pk;
                for (uint64_t m = st; m < hi; m += pk) { om[m - lo]++; res[m - lo] /= p; }
                if (pk > hi / p) break;
            }
        }
        for (uint64_t i = 0; i < n; i++) {
            if (res[i] > 1) om[i]++;
            uint64_t m = lo + i;
            for (int a = 0; a < 4; a++) {
                uint8_t ind = om[i] >= Ks[a]; tot[a] += ind;
                for (int c = 0; c < 2; c++) {
                    uint64_t L = Ls[c]; uint64_t slot = m % L;
                    cnt[a][c] += ind; cnt[a][c] -= ring[a][c][slot]; ring[a][c][slot] = ind;
                    if (m >= L && cnt[a][c] > mx[a][c]) { mx[a][c] = cnt[a][c]; mxpos[a][c] = m; }
                }
            }
            if (m == nextd || m == Nmax) {
                for (int a = 0; a < 4; a++) for (int c = 0; c < 2; c++)
                    printf("%llu\t%d\t%llu\t%.4f\t%llu\t%.5f\n", (unsigned long long)m, Ks[a], (unsigned long long)Ls[c], (double)mx[a][c] / Ls[c],
                           (unsigned long long)mxpos[a][c], (double)tot[a] / m);
                fflush(stdout); nextd *= 10;
            }
        }
    }
    return 0;
}
