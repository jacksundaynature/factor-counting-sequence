/* thm.c -- numerical checks of notes/04 §23 (Theorem E, Lemma 23.2 inputs, Theorem F) on a stored prefix.
 * Usage: thm F.bin outdir
 * (1) window counter lemma: for windows (T,N] with T = N^0.8 and N/2, N in {1e6,1e7,1e8, Nmax-1}, for every v with h(v) > 0:
 *       R(v) = (c_T(v), c_N(v)], |R| = h + P (checked), #(Phi ∩ R(v)) <= P(v) + x(v)   [claim]
 *     for Phi = {Omega < K} (K = 2,3,4,6,8), primes (Omega = 1, plus 1), integers coprime to 30.
 *     Derived: h <= (kap/(1-kap)) P + (c + x)/(1-kap), kap = max fraction of non-Phi integers in intervals of length c (c in {1e3,1e4})
 *     inside [1, W]; reports violations and the max ratio h / bound.
 * (2) Theorem E quantities; (3) Theorem F counts; (5) #{m <= N : F(m) <= V}.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static uint32_t *spf; static uint8_t *Om;
static int ndiv(uint32_t x, uint32_t *d) {
    uint32_t p[16]; int e[16], np = 0;
    while (x > 1) { uint32_t q = spf[x]; int c = 0; while (x % q == 0) { x /= q; c++; } p[np] = q; e[np] = c; np++; }
    int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) { int cur = nd; uint32_t pk = 1; for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
    return nd;
}
#define NPHI 7
int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t Nmax = st.st_size / 4 - 2; /* need F(N+1) */
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    const char *dir = argv[2]; char b[1024];
    uint32_t V = 0; for (uint64_t i = 0; i <= Nmax + 1; i++) if (F[i] > V) V = F[i];
    uint64_t W = (uint64_t)V * 2 + 1000; /* counters of occurring values stay below this (checked) */
    if (W > Nmax + 2) W = Nmax + 2;
    spf = calloc(W + 1, 4); Om = calloc(W + 1, 1);
    for (uint64_t i = 2; i <= W; i++) if (!spf[i]) for (uint64_t k = i; k <= W; k += i) if (!spf[k]) spf[k] = i;
    for (uint64_t i = 2; i <= W; i++) Om[i] = Om[i / spf[i]] + 1;
    /* Phi indicator prefix sums: 0..4: Omega<K for K=2,3,4,6,8; 5: primes or 1; 6: coprime to 30 */
    int Ks[5] = {2, 3, 4, 6, 8};
    uint32_t *pre[NPHI];
    for (int f = 0; f < NPHI; f++) { pre[f] = malloc(4 * (W + 2)); pre[f][0] = 0; }
    for (uint64_t m = 1; m <= W; m++) for (int f = 0; f < NPHI; f++) {
        int in;
        if (f < 5) in = Om[m] < Ks[f]; else if (f == 5) in = (m == 1) || (Om[m] == 1); else in = (m % 2) && (m % 3) && (m % 5);
        pre[f][m] = pre[f][m - 1] + in;
    }
    const char *phn[NPHI] = {"Omega<2", "Omega<3", "Omega<4", "Omega<6", "Omega<8", "primes+1", "coprime30"};
    /* kappa(c): max fraction of non-Phi integers in intervals of length c inside [1, W] */
    double kap[NPHI][2]; uint64_t cs[2] = {1000, 10000};
    for (int f = 0; f < NPHI; f++) for (int ci = 0; ci < 2; ci++) {
        uint64_t c = cs[ci]; uint32_t mn = UINT32_MAX;
        for (uint64_t s = 0; s + c <= W; s++) { uint32_t in = pre[f][s + c] - pre[f][s]; if (in < mn) mn = in; }
        kap[f][ci] = 1.0 - (double)mn / c;
    }
    snprintf(b, sizeof b, "%s/window_lemma.tsv", dir); FILE *fo = fopen(b, "w");
    fprintf(fo, "# W=%llu (integer range for Phi); kappa(c) = max non-Phi fraction over intervals of length c in [1,W]\n", (unsigned long long)W);
    for (int f = 0; f < NPHI; f++) fprintf(fo, "# %s: kappa(1e3)=%.4f kappa(1e4)=%.4f\n", phn[f], kap[f][0], kap[f][1]);
    fprintf(fo, "N\tT\tPhi\t#v(h>0)\trange_len_mismatch\tLEMMA_VIOLATIONS\tmax(#PhiR-(P+x))\tmean slack (P+x-#PhiR)/|R|\tc\tkappa\tDERIVED_VIOLATIONS\tmax h/bound\n");
    uint64_t Ns[4] = {1000000, 10000000, 100000000, Nmax};
    uint32_t *occT = calloc(V + 1, 4), *h = calloc(V + 1, 4), *x = calloc(V + 1, 4 * NPHI);
    uint64_t *P = calloc(V + 1, 8);
    uint32_t d[4096];
    for (int ni = 0; ni < 4; ni++) for (int wi = 0; wi < 2; wi++) {
        uint64_t N = Ns[ni]; if (N > Nmax) continue;
        uint64_t T = wi == 0 ? (uint64_t)pow((double)N, 0.8) : N / 2;
        memset(occT, 0, 4 * (V + 1)); memset(h, 0, 4 * (V + 1)); memset(x, 0, 4 * (V + 1) * NPHI); memset(P, 0, 8 * (V + 1));
        for (uint64_t n = 0; n <= T; n++) occT[F[n]]++;
        for (uint64_t n = T + 1; n <= N; n++) {
            uint32_t v = F[n], y = F[n + 1]; h[v]++;
            for (int f = 0; f < NPHI; f++) if (pre[f][y] - pre[f][y - 1]) x[(uint64_t)v * NPHI + f]++;
        }
        /* P(v) = sum over proper divisors e>1 of h(e): push h(e) to multiples (only needed for v with h>0) */
        uint64_t nv = 0, mism = 0;
        uint64_t viol[NPHI] = {0}, dviol[NPHI][2] = {{0}}; int64_t worst[NPHI]; double slack[NPHI] = {0}, maxr[NPHI][2] = {{0}};
        for (int f = 0; f < NPHI; f++) worst[f] = INT64_MIN;
        for (uint32_t v = 2; v <= V; v++) if (h[v]) {
            nv++;
            int nd = ndiv(v, d); uint64_t cT = 0, Pv = 0;
            for (int j = 0; j < nd; j++) { cT += occT[d[j]]; if (d[j] > 1 && d[j] < v && d[j] <= V) Pv += h[d[j]]; }
            /* c_N(v) directly */
            uint64_t cN = 0; for (int j = 0; j < nd; j++) { uint32_t e = d[j]; cN += occT[e] + (e <= V ? h[e] : 0); }
            if (cN - cT != h[v] + Pv) mism++;
            if (cN > W) { fprintf(stderr, "counter beyond W\n"); return 1; }
            for (int f = 0; f < NPHI; f++) {
                int64_t phiR = (int64_t)pre[f][cN] - pre[f][cT];
                int64_t rhs = (int64_t)Pv + x[(uint64_t)v * NPHI + f];
                if (phiR > rhs) viol[f]++;
                if (phiR - rhs > worst[f]) worst[f] = phiR - rhs;
                slack[f] += (double)(rhs - phiR) / (cN - cT);
                for (int ci = 0; ci < 2; ci++) {
                    double k = kap[f][ci]; if (k >= 1) continue;
                    double bound = k / (1 - k) * Pv + (cs[ci] + x[(uint64_t)v * NPHI + f]) / (1 - k);
                    if (h[v] > bound + 1e-9) dviol[f][ci]++;
                    if (h[v] / bound > maxr[f][ci]) maxr[f][ci] = h[v] / bound;
                }
            }
        }
        for (int f = 0; f < NPHI; f++) for (int ci = 0; ci < 2; ci++)
            fprintf(fo, "%llu\t%llu\t%s\t%llu\t%llu\t%llu\t%lld\t%.4f\t%llu\t%.4f\t%llu\t%.4f\n", (unsigned long long)N, (unsigned long long)T, phn[f], (unsigned long long)nv,
                    (unsigned long long)mism, (unsigned long long)viol[f], (long long)worst[f], slack[f] / nv, (unsigned long long)cs[ci], kap[f][ci],
                    (unsigned long long)dviol[f][ci], maxr[f][ci]);
        fflush(fo);
    }
    fclose(fo);
    /* (2) Theorem E, (3) Theorem F, (5) small counts */
    snprintf(b, sizeof b, "%s/theoremE.tsv", dir); FILE *fe = fopen(b, "w");
    fprintf(fe, "N\teps\tA=#{F<=N^(1-eps)}/N\tB=max_{d<N^(1-2eps)} occ(d)\targmax\tN^(1-eps-delta),delta=.01\ttau_max\t#heavy(occ>N^(1-eps)/tau_max)\t#heavy>=N^(1-2eps)\t|H'|\t#n:F(n),F(n+1) in H'\t|H'|^2\tpigeonhole_fail(F(n+1)>V but max_{d|F(n)} occ_n(d) < F(n+1)/tau(F(n)))\n");
    snprintf(b, sizeof b, "%s/theoremF.tsv", dir); FILE *ff = fopen(b, "w");
    fprintf(ff, "N\tK\t#{n in (N^0.8,N] : Omega(F(n)) < K}\tfraction of window\n");
    snprintf(b, sizeof b, "%s/smallcount.tsv", dir); FILE *fs = fopen(b, "w");
    fprintf(fs, "N\tM=occ(3)\tV\t#{m<=N: F(m)<=V}\tratio_to_M\n");
    uint32_t *occ = calloc(V + 1, 4);
    uint64_t pf[3] = {0}; double epss[3] = {0.05, 0.1, 0.15};
    uint64_t nextN = 1000000; uint32_t taumax = 0;
    for (uint64_t n = 0; n <= Nmax; n++) {
        uint32_t v = F[n];
        /* pigeonhole step check, done before updating occ with... occ_n includes F(n) */
        occ[v]++;
        { int nd = ndiv(v, d); if ((uint32_t)nd > taumax) taumax = nd;
          if (n >= 1000) { uint32_t mx = 0; for (int j = 0; j < nd; j++) if (occ[d[j]] > mx) mx = occ[d[j]];
            for (int e = 0; e < 3; e++) { double Vt = pow((double)nextN, 1 - epss[e]); if (F[n + 1] > Vt && (double)mx * nd < F[n + 1]) pf[e]++; } } }
        if (n == nextN || n == Nmax) {
            uint64_t N = n;
            for (int e = 0; e < 3; e++) {
                double eps = epss[e], Vt = pow((double)N, 1 - eps), lim = pow((double)N, 1 - 2 * eps);
                uint64_t A = 0; for (uint32_t u = 1; u <= V && u <= Vt; u++) A += occ[u];
                uint32_t Bm = 0, arg = 0; for (uint32_t u = 1; u < lim && u <= V; u++) if (occ[u] > Bm) { Bm = occ[u]; arg = u; }
                double thr = Vt / taumax; uint64_t nh = 0, nh2 = 0;
                for (uint32_t u = 1; u <= V; u++) if (occ[u] > thr) { nh++; if (u >= lim) nh2++; }
                /* H' = {d k : d heavy >= lim, k <= 2N^{2eps}}: size bound and pair count (only if nonempty) */
                uint64_t Hs = 0, pairs = 0;
                if (nh2) {
                    uint8_t *inH = calloc(V + 2, 1); double kmax = 2 * pow((double)N, 2 * eps);
                    for (uint32_t u = (uint32_t)lim; u <= V; u++) if (occ[u] > thr) for (uint64_t k = 1; k <= kmax && (uint64_t)u * k <= V + 1; k++) inH[u * k] = 1;
                    for (uint32_t u = 1; u <= V + 1; u++) Hs += inH[u];
                    for (uint64_t m = 0; m < N; m++) if (inH[F[m]] && inH[F[m + 1]]) pairs++;
                    free(inH);
                }
                fprintf(fe, "%llu\t%.2f\t%.4f\t%u\t%u\t%.0f\t%u\t%llu\t%llu\t%llu\t%llu\t%.3g\t%llu\n", (unsigned long long)N, eps, (double)A / (N + 1), Bm, arg,
                        pow((double)N, 1 - eps - 0.01), taumax, (unsigned long long)nh, (unsigned long long)nh2, (unsigned long long)Hs, (unsigned long long)pairs,
                        (double)Hs * Hs, (unsigned long long)pf[e]);
            }
            uint64_t T = (uint64_t)pow((double)N, 0.8);
            for (int K = 1; K <= 6; K++) { uint64_t c = 0; for (uint64_t m = T + 1; m <= N; m++) if (Om[F[m]] < K && F[m] > 1) c++; else if (F[m] == 1 && K >= 1) c++;
                fprintf(ff, "%llu\t%d\t%llu\t%.4f\n", (unsigned long long)N, K, (unsigned long long)c, (double)c / (N - T)); }
            for (uint32_t Vv = 10; Vv <= 10000; Vv *= 10) { uint64_t c = 0; for (uint32_t u = 1; u <= Vv; u++) c += occ[u];
                fprintf(fs, "%llu\t%u\t%u\t%llu\t%.3f\n", (unsigned long long)N, occ[3], Vv, (unsigned long long)c, (double)c / occ[3]); }
            fflush(fe); fflush(ff); fflush(fs);
            nextN = (nextN * 10 > Nmax && nextN < Nmax) ? Nmax : nextN * 10;
            memset(pf, 0, sizeof pf);
        }
    }
    fclose(fe); fclose(ff); fclose(fs);
    return 0;
}
