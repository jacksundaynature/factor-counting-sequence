/* cross.c -- crossing events of the barrier lemma (notes/03 Lemma 2.5), on a stored run.
 * For sampled integers x, track the counter D_s(x) = #{j <= s : F(j) | x}. Each time D(x) steps onto an
 * integer g with X_f(s) < g <= max F(0..s) and g not yet a value, record the successor F(s+1) (<= g; = g only
 * if g is discovered right then). At the end the event is flagged "g never a value up to N".
 * Classes: A = x = F(t) for random t in [N/2, N] (actual late terms); B = x uniform in [X_f(N), max F(0..N)].
 * Usage: cross F.bin K seed outdir
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static uint64_t rs;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
typedef struct { uint32_t g, succ, s; uint8_t cls; } ev_t;

int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    int K = atoi(argv[2]); rs = strtoull(argv[3], 0, 10) * 2654435761ULL + 1;
    const char *dir = argv[4];
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    uint8_t *seen = calloc(V + 2, 1);
    for (uint64_t i = 0; i <= N; i++) seen[F[i]] = 1;
    uint32_t xfN = 1; while (seen[xfN]) xfN++;
    uint32_t *xs = malloc(sizeof(uint32_t) * 2 * K); uint8_t *cl = malloc(2 * K);
    for (int i = 0; i < K; i++) { xs[i] = F[N / 2 + rnd() % (N / 2)]; cl[i] = 0; }
    for (int i = 0; i < K; i++) { xs[K + i] = xfN + rnd() % (V - xfN + 1); cl[K + i] = 1; }
    int NX = 2 * K;
    /* inverted index divisor -> sample ids (trial division; x <= V ~ 2.5e7) */
    uint32_t *cnt = calloc(V + 2, 4);
    for (int i = 0; i < NX; i++) { uint32_t x = xs[i]; for (uint32_t d = 1; (uint64_t)d * d <= x; d++) if (x % d == 0) { cnt[d]++; if (d != x / d) cnt[x / d]++; } }
    uint64_t *off = malloc(8 * (V + 3)); off[0] = 0; for (uint32_t d = 0; d <= V + 1; d++) off[d + 1] = off[d] + cnt[d];
    uint32_t *lst = malloc(4 * off[V + 2]); memset(cnt, 0, 4 * (V + 2));
    for (int i = 0; i < NX; i++) { uint32_t x = xs[i]; for (uint32_t d = 1; (uint64_t)d * d <= x; d++) if (x % d == 0) { lst[off[d] + cnt[d]++] = i; if (d != x / d) lst[off[x / d] + cnt[x / d]++] = i; } }
    uint32_t *D = calloc(NX, 4);
    memset(seen, 0, V + 2);
    uint64_t cap = 60000000, ne = 0; ev_t *ev = malloc(sizeof(ev_t) * cap);
    uint32_t xf = 1, mx = 0;
    for (uint64_t s = 0; s < N; s++) {
        uint32_t d = F[s];
        seen[d] = 1; while (seen[xf]) xf++; if (d > mx) mx = d;
        for (uint64_t k = off[d]; k < off[d + 1]; k++) {
            uint32_t i = lst[k]; uint32_t g = ++D[i];
            if (g > xf && g <= mx && !seen[g] && ne < cap) { ev[ne].g = g; ev[ne].succ = F[s + 1]; ev[ne].s = (uint32_t)s; ev[ne].cls = cl[i]; ne++; }
        }
    }
    for (uint32_t i = 0; i <= N; i++) seen[F[i]] = 1;
    /* histogram of succ/g in bins of 0.02, by class and by "g never a value" */
    static uint64_t h[2][2][51]; uint64_t tot[2][2] = {{0}}, eq[2][2] = {{0}}, viol = 0;
    for (uint64_t e = 0; e < ne; e++) {
        int nv = !seen[ev[e].g];
        double r = (double)ev[e].succ / ev[e].g; int bi = (int)(r / 0.02); if (bi > 50) bi = 50;
        h[ev[e].cls][nv][bi]++; tot[ev[e].cls][nv]++;
        if (ev[e].succ == ev[e].g) eq[ev[e].cls][nv]++;
        if (nv && ev[e].succ >= ev[e].g) viol++;
    }
    char b[1024]; snprintf(b, sizeof b, "%s/crossing.tsv", dir); FILE *f = fopen(b, "w");
    fprintf(f, "# N=%llu K=%d per class; events=%llu (cap %llu); lemma violations (g never a value, succ>=g): %llu\n", (unsigned long long)N, K,
            (unsigned long long)ne, (unsigned long long)cap, (unsigned long long)viol);
    fprintf(f, "# events: A(late terms) g-nonvalue %llu, g-later-value %llu (succ==g: %llu); B(uniform) g-nonvalue %llu, g-later-value %llu (succ==g: %llu)\n",
            (unsigned long long)tot[0][1], (unsigned long long)tot[0][0], (unsigned long long)eq[0][0], (unsigned long long)tot[1][1], (unsigned long long)tot[1][0], (unsigned long long)eq[1][0]);
    fprintf(f, "bin_succ/g_lo\tA_nonvalue\tA_latervalue\tB_nonvalue\tB_latervalue\n");
    for (int i = 0; i <= 50; i++) fprintf(f, "%.2f\t%.5f\t%.5f\t%.5f\t%.5f\n", i * 0.02, tot[0][1] ? (double)h[0][1][i] / tot[0][1] : 0, tot[0][0] ? (double)h[0][0][i] / tot[0][0] : 0,
                                          tot[1][1] ? (double)h[1][1][i] / tot[1][1] : 0, tot[1][0] ? (double)h[1][0][i] / tot[1][0] : 0);
    fclose(f);
    return 0;
}
