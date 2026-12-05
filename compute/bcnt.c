/* bcnt.c -- "sweeping counters" mean-field test .
 * Input: occ.bin (occ_N[0..max], uint32) and s1.bin (first successor of each value) as dumped by fc (FC_OCC, FC_S1).
 * Usage: bcnt occ.bin s1.bin N outdir tag
 * Definitions: M = occ(3); c(v) = sum_{d|v} occ(d) (counter of v at time N); kappa(v) = c(v)/M; cv = occ(v)/M.
 * Outputs:
 *   counters_<tag>.tsv : v <= 5000 with occ(v) > 0: occ, c(v), kappa, cv, s1, mean successor gap ~ (c(v)-s1)/occ(v),
 *                        kappa/cv, coverage occ/(c - s1 + 1).
 *   seenpred_<tag>.tsv : per bin of y/M (width 0.1): measured fraction of integers seen, and two independence predictions
 *       P1(seen) = 1 - exp(-sum_{v: c(v) > y} occ(v)/c(v))                              (counter range [0, c(v)])
 *       P2(seen) = 1 - prod_{v: s1(v) <= y <= c(v)} (1 - occ(v)/(c(v) - s1(v) + 1))    (counter range [s1, c])
 *       and the expected number of producers covering y (sum of the rates), restricted variants by producer size.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static void *mapf(const char *p, size_t *n) { int fd = open(p, O_RDONLY); struct stat st; fstat(fd, &st); *n = st.st_size; return mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0); }

int main(int argc, char **argv) {
    size_t no, ns; const uint32_t *occ = mapf(argv[1], &no), *s1 = mapf(argv[2], &ns);
    double Nn = atof(argv[3]); const char *dir = argv[4], *tag = argv[5];
    uint64_t V = no / 4 - 1; /* max value */
    double M = occ[3];
    /* counters c(v) for v <= CV (values can produce up to ~ counter of the largest occurring v) */
    uint64_t CV = V;
    uint64_t *c = calloc(CV + 1, 8);
    for (uint64_t d = 1; d <= V; d++) if (occ[d]) for (uint64_t m = d; m <= CV; m += d) c[m] += occ[d];
    char b[1024];
    snprintf(b, sizeof b, "%s/counters_%s.tsv", dir, tag); FILE *f = fopen(b, "w");
    fprintf(f, "# N=%.0f M=occ(3)=%.0f max=%llu\nv\tocc\tc(v)\tkappa=c/M\tcv=occ/M\ts1\tmean_gap=(c-s1)/occ\tkappa/cv\tcoverage=occ/(c-s1+1)\n", Nn, M, (unsigned long long)V);
    for (uint64_t v = 2; v <= 5000 && v <= V; v++) if (occ[v]) {
        double cc = c[v];
        fprintf(f, "%llu\t%u\t%.0f\t%.4f\t%.5f\t%u\t%.3f\t%.3f\t%.4f\n", (unsigned long long)v, occ[v], cc, cc / M, occ[v] / M, s1[v],
                (cc - s1[v]) / occ[v], cc / occ[v], occ[v] / (cc - s1[v] + 1));
    }
    fclose(f);
    /* predictions on bins of y/M of width W */
    double W = 0.1; int NB = (int)(1.2 * V / M / W) + 2; if (NB > 4000) NB = 4000;
    double *r1 = calloc(NB + 2, 8), *l2 = calloc(NB + 2, 8), *r2 = calloc(NB + 2, 8);
    double *r1s = calloc(NB + 2, 8), *r1b = calloc(NB + 2, 8); /* r1 split: producers v < X_f/?, here v <= 1000 vs > 1000 */
    for (uint64_t v = 2; v <= V; v++) if (occ[v]) {
        double cc = c[v];
        /* variant 1: rate occ/c on [0, c] -> add to all bins with y < c: difference array at bin of c */
        int bc = (int)(cc / M / W); if (bc > NB) bc = NB;
        double w1 = occ[v] / cc;
        r1[0] += w1; r1[bc + 1] -= w1;  /* bins 0..bc */
        if (v <= 1000) { r1s[0] += w1; r1s[bc + 1] -= w1; } else { r1b[0] += w1; r1b[bc + 1] -= w1; }
        /* variant 2: on [s1, c] */
        if (s1[v]) {
            double len = cc - s1[v] + 1; double p = occ[v] / len; if (p > 1) p = 1;
            int ba = (int)(s1[v] / M / W); if (ba > NB) ba = NB;
            double lp = (p >= 1) ? -50 : log(1 - p);
            l2[ba] += lp; l2[bc + 1] -= lp; r2[ba] += p; r2[bc + 1] -= p;
        }
    }
    /* measured seen fraction per bin */
    double *seen = calloc(NB + 2, 8), *tot = calloc(NB + 2, 8);
    for (uint64_t y = 1; y <= V; y++) { int bi = (int)(y / M / W); if (bi > NB) bi = NB; tot[bi]++; if (occ[y]) seen[bi]++; }
    snprintf(b, sizeof b, "%s/seenpred_%s.tsv", dir, tag); f = fopen(b, "w");
    fprintf(f, "# N=%.0f M=%.0f max/M=%.2f; X_f/M see checkpoints\ny/M_lo\tmeasured_seen\tP1_pred_seen\tP2_pred_seen\tsum_rates_v1\tsum_rates_v1_from_v<=1000\tsum_rates_v1_from_v>1000\tsum_rates_v2\n", Nn, M, V / M);
    double a1 = 0, a2 = 0, a3 = 0, a1s = 0, a1b = 0;
    for (int i = 0; i <= NB; i++) {
        a1 += r1[i]; a2 += l2[i]; a3 += r2[i]; a1s += r1s[i]; a1b += r1b[i];
        if (tot[i] == 0) continue;
        fprintf(f, "%.1f\t%.4f\t%.4f\t%.4f\t%.4f\t%.4f\t%.4f\t%.4f\n", i * W, seen[i] / tot[i], 1 - exp(-a1), 1 - exp(a2), a1, a1s, a1b, a3);
    }
    fclose(f);
    return 0;
}
