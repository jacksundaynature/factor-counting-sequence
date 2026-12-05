/* projS.c -- the proj_S family: c(n+1) = #{ j <= n : g_S(c(j)) | g_S(c(n)) }, g_S = S-smooth part.
 * Streaming, classes indexed by exponent vectors (mixed radix).  Usage:
 *   projS N "p1,p2,..." outprefix [seed list "a,b,c"]        (default seed (1))
 * Outputs <outprefix>_decades.tsv : per decade: fraction of terms coprime to S (class 1) vs delta, longest stretch without
 *            a coprime term ending in the decade, max value, mex.
 *         <outprefix>_classes.tsv : at the end, for classes s with h(s) >= 1 and s <= 10^6: h(s), Pi(s) (sum of h over proper
 *            divisors), ratio h/(kappa*Pi + P/delta) [proved-type bound of 05 Thm 3.2 Step 1], and h(s)*s/(delta*N) (prediction
 *            of g_S(uniform integer): P(class=s) = delta/s).
 *         <outprefix>_kernel.tsv : transition counts between collapsed classes (exponents capped at 2) over the second half,
 *            with the row-wise total variation distance to the marginal successor law and to the g_S(uniform) law.
 * With a seed file mode: projS N "2,3" - seeds.txt  -> one summary line per seed (stdout).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static int np; static uint32_t P[8]; static int emax[8]; static uint64_t radix[9];
static uint32_t *h; static uint64_t NC;
static int expo(uint64_t x, int *e) { for (int i = 0; i < np; i++) { e[i] = 0; while (x % P[i] == 0) { x /= P[i]; e[i]++; } } return 0; }
static uint64_t cidx(const int *e) { uint64_t c = 0; for (int i = 0; i < np; i++) c += e[i] * radix[i]; return c; }
static uint64_t count_div(const int *e) { /* sum of h over all exponent vectors <= e */
    int f[8] = {0}; uint64_t s = 0;
    for (;;) {
        s += h[cidx(f)];
        int i = 0; while (i < np) { if (f[i] < e[i]) { f[i]++; break; } f[i] = 0; i++; }
        if (i == np) break;
    }
    return s;
}
static uint64_t sval(const int *e) { uint64_t v = 1; for (int i = 0; i < np; i++) for (int k = 0; k < e[i]; k++) v *= P[i]; return v; }

typedef struct { double frac1_2ndhalf; uint64_t longest, first_coprime_after_seed, ncop; uint64_t maxv; } summ;

static summ run(uint64_t N, uint64_t *seed, int ks, FILE *fd, FILE *fcl, FILE *fk, double delta) {
    memset(h, 0, NC * 4);
    int e[8];
    uint64_t cur = 0, n, len = 0, longest = 0, dlongest = 0, ncop_dec = 0, cnt_dec = 0, dlo = 10, ncop_half = 0, firstcop = 0, maxv = 0;
    for (int i = 0; i < ks; i++) { expo(seed[i], e); h[cidx(e)]++; cur = seed[i]; if (seed[i] > maxv) maxv = seed[i]; }
    /* kernel: collapsed classes (exponents capped at 2) */
    int CC = 1; for (int i = 0; i < np; i++) CC *= 3;
    uint64_t *K = fk ? calloc((size_t)CC * CC, 8) : NULL;
    int prevc = -1;
    for (n = ks - 1; n < N; n++) {
        expo(cur, e);
        int cc = 0, mul = 1; for (int i = 0; i < np; i++) { cc += (e[i] > 2 ? 2 : e[i]) * mul; mul *= 3; }
        uint64_t y = count_div(e);
        int f[8]; expo(y, f);
        for (int i = 0; i < np; i++) if (f[i] > emax[i]) { fprintf(stderr, "exponent overflow\n"); exit(1); }
        h[cidx(f)]++;
        int cop = 1; for (int i = 0; i < np; i++) if (f[i]) cop = 0;
        uint64_t t = n + 1;
        if (y > maxv) maxv = y;
        if (cop) { if (!firstcop) firstcop = t; if (len > longest) longest = len; if (len > dlongest) dlongest = len; len = 0; ncop_dec++; if (t > N / 2) ncop_half++; }
        else len++;
        cnt_dec++;
        if (K && t > N / 2) { int c2 = 0, m2 = 1; for (int i = 0; i < np; i++) { c2 += (f[i] > 2 ? 2 : f[i]) * m2; m2 *= 3; } K[(size_t)cc * CC + c2]++; }
        (void)prevc;
        if (getenv("PRINT") && t <= 40) fprintf(stderr, "%llu ", (unsigned long long)y);
        cur = y;
        if (fd && (t == 10 * dlo - 1 || t == N)) {
            if (len > dlongest) dlongest = len;
            uint64_t mex = 1; /* not tracked exactly: skip */ (void)mex;
            fprintf(fd, "%llu\t%llu\t%.5f\t%.5f\t%llu\t%llu\n", (unsigned long long)dlo, (unsigned long long)t, (double)ncop_dec / cnt_dec, delta, (unsigned long long)dlongest, (unsigned long long)maxv);
            fflush(fd);
            ncop_dec = cnt_dec = 0; dlongest = 0; dlo *= 10;
        }
    }
    if (len > longest) longest = len;
    if (getenv("LASTTERM")) fprintf(stderr, "last=%llu\n", (unsigned long long)cur);
    if (fcl) {
        double kappa = 1 / delta - 1, Pp = 1; for (int i = 0; i < np; i++) Pp *= P[i];
        fprintf(fcl, "class_s\texponents\th(s)\tPi(s)\th/(kappa*Pi+P/delta)\th*s/(delta*N)\n");
        for (uint64_t c = 0; c < NC; c++) if (h[c]) {
            int g[8]; uint64_t r = c; for (int i = 0; i < np; i++) { g[i] = r % (emax[i] + 1); r /= (emax[i] + 1); }
            uint64_t s = sval(g); if (s > 1000000) continue;
            uint64_t tot = count_div(g); uint64_t Pi = tot - h[c];
            fprintf(fcl, "%llu\t", (unsigned long long)s); for (int i = 0; i < np; i++) fprintf(fcl, "%d%s", g[i], i < np - 1 ? "," : "\t");
            fprintf(fcl, "%u\t%llu\t%.4f\t%.4f\n", h[c], (unsigned long long)Pi, h[c] / (kappa * Pi + Pp / delta), (double)h[c] * s / (delta * N));
        }
    }
    if (K) {
        /* marginal successor law and the g_S(uniform) law on collapsed classes */
        double *marg = calloc(CC, 8), *unif = calloc(CC, 8), tot = 0;
        for (int a = 0; a < CC; a++) for (int b = 0; b < CC; b++) { marg[b] += K[(size_t)a * CC + b]; tot += K[(size_t)a * CC + b]; }
        for (int b = 0; b < CC; b++) {
            marg[b] /= tot; double p = 1; int r = b;
            for (int i = 0; i < np; i++) { int ee = r % 3; r /= 3; double q = 1.0 / P[i]; p *= (ee < 2) ? pow(q, ee) * (1 - q) : q * q; }
            unif[b] = p;
        }
        fprintf(fk, "from_class(exps capped at 2)\tcount\tTV(row,marginal)\tTV(row,g_S(uniform))\tP(next coprime|row)\n");
        for (int a = 0; a < CC; a++) {
            double rt = 0; for (int b = 0; b < CC; b++) rt += K[(size_t)a * CC + b];
            if (rt == 0) continue;
            double tv1 = 0, tv2 = 0; for (int b = 0; b < CC; b++) { double pr = K[(size_t)a * CC + b] / rt; tv1 += fabs(pr - marg[b]); tv2 += fabs(pr - unif[b]); }
            int r = a; fprintf(fk, "(");
            for (int i = 0; i < np; i++) { fprintf(fk, "%d%s", r % 3, i < np - 1 ? "," : ")"); r /= 3; }
            fprintf(fk, "\t%.0f\t%.4f\t%.4f\t%.4f\n", rt, tv1 / 2, tv2 / 2, K[(size_t)a * CC + 0] / rt);
        }
        double tv = 0; for (int b = 0; b < CC; b++) tv += fabs(marg[b] - unif[b]);
        fprintf(fk, "# marginal successor class law vs g_S(uniform): TV=%.4f; P(coprime) marginal %.5f vs delta %.5f\n", tv / 2, marg[0], unif[0]);
        free(marg); free(unif); free(K);
    }
    summ S = {(double)ncop_half / (N - N / 2), longest, firstcop, ncop_half, maxv};
    return S;
}

int main(int argc, char **argv) {
    uint64_t N = strtoull(argv[1], 0, 10);
    char *s = argv[2]; np = 0; while (*s) { P[np++] = strtoul(s, &s, 10); if (*s == ',') s++; }
    double delta = 1; NC = 1;
    for (int i = 0; i < np; i++) { delta *= 1 - 1.0 / P[i]; emax[i] = (int)(log((double)N * 4 + 1e6) / log(P[i])) + 1; radix[i] = NC; NC *= emax[i] + 1; }
    h = malloc(NC * 4);
    if (argc >= 5 && !strcmp(argv[3], "-")) {
        FILE *fs = fopen(argv[4], "r"); static char line[1 << 22];
        printf("seed\tfrac_coprime_2nd_half\tdelta\tlongest_coprime_free\tfirst_coprime_time\tmax\n");
        while (fgets(line, sizeof line, fs)) {
            static uint64_t sd[1 << 17]; int k = 0; char *q = line;
            while (*q) { while (*q && (*q < '0' || *q > '9')) q++; if (!*q) break; sd[k++] = strtoull(q, &q, 10); }
            if (!k) continue;
            summ r = run(N, sd, k, NULL, NULL, NULL, delta);
            line[strcspn(line, "\n")] = 0;
            printf("%s\t%.5f\t%.5f\t%llu\t%llu\t%llu\n", line, r.frac1_2ndhalf, delta, (unsigned long long)r.longest, (unsigned long long)r.first_coprime_after_seed, (unsigned long long)r.maxv);
            fflush(stdout);
        }
        return 0;
    }
    char b[1024];
    uint64_t sd[4096]; int k = 0;
    if (argc >= 5) { char *q = argv[4]; while (*q) { while (*q && (*q < '0' || *q > '9')) q++; if (!*q) break; sd[k++] = strtoull(q, &q, 10); } }
    else { sd[0] = 1; k = 1; }
    snprintf(b, sizeof b, "%s_decades.tsv", argv[3]); FILE *fd = fopen(b, "w");
    fprintf(fd, "decade_lo\tt\tfrac_coprime\tdelta\tlongest_coprime_free_stretch_in_decade\tmax_value\n");
    snprintf(b, sizeof b, "%s_classes.tsv", argv[3]); FILE *fcl = fopen(b, "w");
    snprintf(b, sizeof b, "%s_kernel.tsv", argv[3]); FILE *fk = fopen(b, "w");
    summ r = run(N, sd, k, fd, fcl, fk, delta);
    printf("N=%llu S=%s delta=%.5f frac_coprime(2nd half)=%.5f longest=%llu max=%llu\n", (unsigned long long)N, argv[2], delta, r.frac1_2ndhalf, (unsigned long long)r.longest, (unsigned long long)r.maxv);
    fclose(fd); fclose(fcl); fclose(fk);
    return 0;
}
