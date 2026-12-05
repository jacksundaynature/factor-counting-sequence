/* var.c -- simulator for variants of the factor-counting scheme.
 *
 * Everything is in "index form": the sequence is c(0), c(1), ... of positive integers (0 allowed for some
 * relations), the element of the underlying (pre)ordered set is e(c), and
 *     c(n+1) = #{ j <= n : e(c(j)) R e(c(n)) }.
 * For e = id this is a(n+1) = #{ j <= n : a(j) R a(n) }.
 *
 * Usage: var VARIANT N [seed] [param]
 * Variants (param in brackets):
 *   eq, le, ge, div, mult, cop (gcd=1), gcd (gcd>1), mod [m], pp (prime-power or 1 divisors), pdiv (prime divisors),
 *   sq (a(j)^2 | a(n)), dist (distinct earlier values dividing), proper (a(j)|a(n), a(j)!=a(n)), jlt (j<n),
 *   proj [P] (divisibility of P-smooth parts), sqf (e = n-th squarefree, |), sm3 (e = n-th 3-smooth, |),
 *   sm5, cantor (N^2 product order, Cantor enumeration), bits (subsets, e(c) = binary of c-1), tree (heap ancestor),
 *   perm [L] (chain, e reverses blocks of length L), swap (chain, e swaps 2k-1,2k),
 *   divoff [K] (a(n+1) = K + #{j<=n: a(j)|a(n)}, shift), divcap [T] (a(j)|a(n) or (a(j)<=T... see code)
 * Prints: first terms, distinct count, mex, max, occurrences/last occurrence of small values, top values.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef uint32_t u32; typedef uint64_t u64;
static u32 *spf; static u64 CAP;
static u32 *occ, *lastv, *firstv;
static const char *V; static long PARAM;

static void sieve(u64 M) {
    spf = calloc(M + 1, sizeof(u32));
    for (u64 i = 2; i <= M; i++) {
        if (spf[i]) continue;
        spf[i] = (u32)i;
        if (i * i <= M) for (u64 k = i * i; k <= M; k += i) if (!spf[k]) spf[k] = (u32)i;
    }
}
static int factor(u32 x, u32 *p, int *e) {
    int np = 0;
    while (x > 1) { u32 q = spf[x]; int c = 0; while (x % q == 0) { x /= q; c++; } p[np] = q; e[np] = c; np++; }
    return np;
}
static int divisors(u32 x, u32 *d) {
    u32 p[16]; int e[16]; int np = factor(x, p, e); int nd = 1; d[0] = 1;
    for (int i = 0; i < np; i++) { int cur = nd; u32 pk = 1;
        for (int k = 1; k <= e[i]; k++) { pk *= p[i]; for (int j = 0; j < cur; j++) d[nd++] = d[j] * pk; } }
    return nd;
}
/* ---------- Fenwick 1D ---------- */
static u32 *fw; static u64 FWN;
static void fw_add(u64 i, int v) { for (i++; i <= FWN; i += i & -i) fw[i] += v; }
static u64 fw_sum(u64 i) { u64 s = 0; if (i >= FWN) i = FWN - 1; for (i++; i > 0; i -= i & -i) s += fw[i]; return s; } /* sum over [0,i] */
/* ---------- Fenwick 2D / 3D ---------- */
static u32 *f2; static int A2, B2;
static void f2_add(int a, int b) { for (int i = a + 1; i <= A2; i += i & -i) for (int j = b + 1; j <= B2; j += j & -j) f2[(size_t)i * (B2 + 1) + j]++; }
static u64 f2_sum(int a, int b) { u64 s = 0; for (int i = a + 1; i > 0; i -= i & -i) for (int j = b + 1; j > 0; j -= j & -j) s += f2[(size_t)i * (B2 + 1) + j]; return s; }
static u32 *f3; static int A3, B3, C3;
#define I3(i, j, k) (((size_t)(i) * (B3 + 1) + (j)) * (C3 + 1) + (k))
static void f3_add(int a, int b, int c) { for (int i = a + 1; i <= A3; i += i & -i) for (int j = b + 1; j <= B3; j += j & -j) for (int k = c + 1; k <= C3; k += k & -k) f3[I3(i, j, k)]++; }
static u64 f3_sum(int a, int b, int c) { u64 s = 0; for (int i = a + 1; i > 0; i -= i & -i) for (int j = b + 1; j > 0; j -= j & -j) for (int k = c + 1; k > 0; k -= k & -k) s += f3[I3(i, j, k)]; return s; }
/* ---------- enumerations ---------- */
static u32 *sqf, *sqfinv;          /* sqf[c] = c-th squarefree (1-based), inverse */
static short *ea, *eb, *ec;         /* exponent vectors of c-th smooth number */
typedef struct { double l; short a, b, c; } SM;
static int smcmp(const void *x, const void *y) { double d = ((SM *)x)->l - ((SM *)y)->l; return d < 0 ? -1 : d > 0; }
static void gen_smooth(u64 N, int k) {
    double l2 = log(2), l3 = log(3), l5 = log(5);
    double L = (k == 2) ? sqrt(2 * l2 * l3 * (double)N) + 8 : cbrt(6 * l2 * l3 * l5 * (double)N) + 8;
    size_t cap = (size_t)(1.3 * N) + 1000, n = 0; SM *s = malloc(cap * sizeof(SM));
    for (int a = 0; a * l2 <= L; a++) for (int b = 0; a * l2 + b * l3 <= L; b++) {
        if (k == 2) { if (n >= cap) { cap *= 2; s = realloc(s, cap * sizeof(SM)); } s[n++] = (SM){a * l2 + b * l3, a, b, 0}; }
        else for (int c = 0; a * l2 + b * l3 + c * l5 <= L; c++) { if (n >= cap) { cap *= 2; s = realloc(s, cap * sizeof(SM)); } s[n++] = (SM){a * l2 + b * l3 + c * l5, a, b, c}; }
    }
    if (n < N + 2) { fprintf(stderr, "smooth gen too small %zu\n", n); exit(1); }
    qsort(s, n, sizeof(SM), smcmp);
    ea = malloc((N + 3) * sizeof(short)); eb = malloc((N + 3) * sizeof(short)); ec = malloc((N + 3) * sizeof(short));
    int ma = 0, mb = 0, mc = 0;
    for (u64 i = 0; i < N + 2; i++) { ea[i + 1] = s[i].a; eb[i + 1] = s[i].b; ec[i + 1] = s[i].c;
        if (s[i].a > ma) ma = s[i].a; if (s[i].b > mb) mb = s[i].b; if (s[i].c > mc) mc = s[i].c; }
    free(s);
    if (k == 2) { A2 = ma + 1; B2 = mb + 1; f2 = calloc((size_t)(A2 + 1) * (B2 + 1), 4); }
    else { A3 = ma + 1; B3 = mb + 1; C3 = mc + 1; f3 = calloc((size_t)(A3 + 1) * (B3 + 1) * (C3 + 1), 4);
        if (!f3) { fprintf(stderr, "alloc f3\n"); exit(1); } }
}
static void cantor(u64 c, int *x, int *y) { /* c >= 1 */
    u64 s = (u64)((sqrt(8.0 * (double)c) - 1) / 2); while (s * (s + 1) / 2 >= c) s--; while ((s + 1) * (s + 2) / 2 < c) s++;
    u64 pos = c - s * (s + 1) / 2 - 1; *x = (int)pos; *y = (int)(s - pos);
}
static u64 permL(u64 c) { /* reverse blocks of length L: block b covers [bL+1, bL+L] */
    u64 L = PARAM, b = (c - 1) / L; return b * L + (L - ((c - 1) % L)); }
static u64 swp(u64 c) { return (c % 2) ? c + 1 : c - 1; }
/* bits: high/low split tables for submask counting over 2*HB bits */
#define HB 12
static u32 *bitT; /* bitT[hi][lowsup] = #values with exact hi part and low part subset of lowsup */
static u64 bits_count(u64 m) { u64 hi = m >> HB, lo = m & ((1 << HB) - 1), s = 0;
    for (u64 h = hi;; h = (h - 1) & hi) { s += bitT[(h << HB) | lo]; if (!h) break; } return s; }
static void bits_add(u64 m) { u64 hi = m >> HB, lo = m & ((1 << HB) - 1), comp = ((1 << HB) - 1) & ~lo;
    for (u64 t = comp;; t = (t - 1) & comp) { bitT[(hi << HB) | (lo | t)]++; if (!t) break; } }
/* proj: P-smooth part */
static u32 radf(u32 x) { u32 r = 1; while (x > 1) { u32 q = spf[x]; r *= q; while (x % q == 0) x /= q; } return r; }
static int nS = -1; static u32 Sp[64];
static u32 Psm(u32 x) { /* S-smooth part; S = env PRIMES (comma list) or primes <= PARAM */
    if (nS < 0) { nS = 0; const char *e = getenv("PRIMES");
        if (e) { char buf[512]; strncpy(buf, e, 511); buf[511] = 0; for (char *t = strtok(buf, ","); t; t = strtok(0, ",")) Sp[nS++] = atoi(t); }
        else for (u32 p = 2; p <= (u32)PARAM; p++) if (spf[p] == p) Sp[nS++] = p; }
    static int rule = -2; static long rp = 0;
    if (rule == -2) { const char *r = getenv("PSET"); rule = -1;
        if (r) { if (!strncmp(r, "mod4_1", 6)) rule = 1; else if (!strncmp(r, "mod4_3", 6)) rule = 3; else if (!strncmp(r, "odd", 3)) rule = 5;
                 else if (!strncmp(r, "gt", 2)) { rule = 6; rp = atol(r + 2); } else if (!strncmp(r, "sq", 2)) rule = 7; else if (!strncmp(r, "pow2idx", 7)) rule = 8; } }
    if (rule >= 0) { /* infinite prime set given by a rule */
        u32 g = 1, y = x;
        while (y > 1) { u32 q = spf[y]; int in = 0;
            if (rule == 1) in = (q % 4 == 1); else if (rule == 3) in = (q % 4 == 3); else if (rule == 5) in = (q > 2);
            else if (rule == 6) in = (q > (u32)rp);
            else if (rule == 7) { /* primes of the form k^2+1 : sum 1/p converges? (conjecturally infinite, sum converges) */ u32 k = (u32)sqrt((double)(q - 1)); while ((u64)k * k < q - 1) k++; while ((u64)k * k > q - 1) k--; in = ((u64)k * k == q - 1); }
            else if (rule == 8) { /* q = p_k with k a power of 2 : use pi(q) via table */ extern u32 *piTab; u32 k = piTab[q]; in = (k & (k - 1)) == 0; }
            while (y % q == 0) { y /= q; if (in) g *= q; } }
        return g; }
    u32 g = 1; for (int i = 0; i < nS; i++) { u32 p = Sp[i]; while (x % p == 0) { x /= p; g *= p; } } return g; }
u32 *piTab;
static u32 *clsocc;

static u64 modcnt[4096];
static u64 cls1 = 0;
static u32 *divcnt; static u64 zeros = 0; /* divcnt[d] = # earlier values divisible by d (positive values) */
static u32 dbuf[1 << 15];

static u64 count(u64 x, u64 n) {
    const char *v = V; u64 s = 0;
    if (!strcmp(v, "eq")) return occ[x];
    if (!strcmp(v, "le")) return fw_sum(x);
    if (!strcmp(v, "ge")) return (n + 1) - (x ? fw_sum(x - 1) : 0);
    if (!strcmp(v, "perm") || !strcmp(v, "swap")) { u64 ex = !strcmp(v, "perm") ? permL(x) : swp(x); return fw_sum(ex); }
    if (!strcmp(v, "div") || !strcmp(v, "proper") || !strcmp(v, "jlt") || !strcmp(v, "dist") || !strcmp(v, "divoff")) {
        if (x == 0) { /* d | 0 for all d */ s = n + 1; }
        else { int nd = divisors((u32)x, dbuf); for (int i = 0; i < nd; i++) s += !strcmp(v, "dist") ? (occ[dbuf[i]] > 0) : occ[dbuf[i]]; }
        if (!strcmp(v, "proper")) s -= occ[x];
        if (!strcmp(v, "jlt")) s -= 1;
        if (!strcmp(v, "divoff")) s += PARAM - 0; /* note: K added on top of the reflexive count */
        return s;
    }
    if (!strcmp(v, "mult")) return x ? divcnt[x] + zeros : zeros;
    if (!strcmp(v, "cop") || !strcmp(v, "gcd")) {
        u64 c = 0; /* # earlier values coprime to x */
        if (x == 0) c = occ[1];
        else { u32 p[16]; int e[16]; int np = factor((u32)x, p, e);
            for (int m = 0; m < (1 << np); m++) { u32 d = 1; int sg = 1; for (int i = 0; i < np; i++) if (m >> i & 1) { d *= p[i]; sg = -sg; }
                c += sg * (long long)divcnt[d]; }
            /* zeros: gcd(0,x)=x, coprime iff x=1 */
            if (x == 1) c += zeros; }
        if (!strcmp(v, "cop")) return c;
        /* gcd>1 : pairs with gcd != 1 ; gcd(0,0)=0 treated as >1 ; gcd(1,1)=1 */
        return (n + 1) - c;
    }
    if (!strcmp(v, "mod")) return modcnt[x % PARAM];
    if (!strcmp(v, "pp") || !strcmp(v, "pdiv") || !strcmp(v, "sq")) {
        if (x == 0) { /* everything relevant divides 0 */
            if (!strcmp(v, "pdiv")) { for (u64 q = 2; q <= CAP; q++) if (spf[q] == q) s += occ[q]; return s; }
            return n + 1; /* approximate: treat as all */ }
        if (!strcmp(v, "sq")) { int nd = divisors((u32)x, dbuf); for (int i = 0; i < nd; i++) { u64 d = dbuf[i]; if (d * d <= x && x % (d * d) == 0) s += occ[d]; } return s; }
        u32 p[16]; int e[16]; int np = factor((u32)x, p, e);
        if (!strcmp(v, "pp")) s += occ[1];
        for (int i = 0; i < np; i++) { u64 q = p[i]; if (!strcmp(v, "pdiv")) s += occ[q]; else for (int k = 1; k <= e[i]; k++, q *= p[i]) s += occ[q]; }
        return s;
    }
    if (!strcmp(v, "depth")) { /* a(j) | a(n) and Omega(a(n)/a(j)) <= PARAM */
        if (x == 0) return n + 1;
        u32 p[16]; int e[16]; int np = factor((u32)x, p, e); int idx[16] = {0};
        for (;;) { /* enumerate exponent vectors f <= e of the cofactor y/d */
            int om = 0; u64 c = 1; for (int i = 0; i < np; i++) { om += idx[i]; for (int k = 0; k < idx[i]; k++) c *= p[i]; }
            if (om <= PARAM) s += occ[x / c];
            int i = 0; while (i < np && idx[i] == e[i]) { idx[i] = 0; i++; } if (i == np) break; idx[i]++; }
        return s; }
    if (!strcmp(v, "rad")) { u32 r = radf((u32)x); int nd = divisors(r, dbuf); for (int i = 0; i < nd; i++) s += clsocc[dbuf[i]]; return s; }
    if (!strcmp(v, "div2")) { /* a(j) | PARAM * a(n) */ u64 y = x * (u64)PARAM; int nd = divisors((u32)y, dbuf); for (int i = 0; i < nd; i++) if (dbuf[i] <= CAP) s += occ[dbuf[i]]; return s; }
    if (!strcmp(v, "proj")) { u32 g = Psm((u32)x); int nd = divisors(g, dbuf); for (int i = 0; i < nd; i++) s += clsocc[dbuf[i]]; return s; }
    if (!strcmp(v, "sqf")) { u32 val = sqf[x]; int nd = divisors(val, dbuf); for (int i = 0; i < nd; i++) s += occ[sqfinv[dbuf[i]]]; return s; }
    if (!strcmp(v, "sm3")) return f2_sum(ea[x], eb[x]);
    if (!strcmp(v, "sm5")) return f3_sum(ea[x], eb[x], ec[x]);
    if (!strcmp(v, "cantor")) { int a, b; cantor(x, &a, &b); return f2_sum(a, b); }
    if (!strcmp(v, "bits")) return bits_count(x - 1);
    if (!strcmp(v, "tree")) { for (u64 y = x; y; y >>= 1) s += occ[y]; return s; }
    fprintf(stderr, "unknown variant %s\n", v); exit(1);
}
static void insert(u64 x) {
    const char *v = V;
    if (!strcmp(v, "le") || !strcmp(v, "ge")) fw_add(x, 1);
    else if (!strcmp(v, "perm")) fw_add(permL(x), 1);
    else if (!strcmp(v, "swap")) fw_add(swp(x), 1);
    else if (!strcmp(v, "mult") || !strcmp(v, "cop") || !strcmp(v, "gcd")) {
        if (x == 0) zeros++; else { int nd = divisors((u32)x, dbuf); for (int i = 0; i < nd; i++) divcnt[dbuf[i]]++; } }
    else if (!strcmp(v, "mod")) modcnt[x % PARAM]++;
    else if (!strcmp(v, "rad")) { u32 r = radf((u32)x); clsocc[r]++; if (r == 1) cls1++; }
    else if (!strcmp(v, "proj")) { u32 g = Psm((u32)x); clsocc[g]++; if (g == 1) cls1++; }
    else if (!strcmp(v, "sm3")) f2_add(ea[x], eb[x]);
    else if (!strcmp(v, "sm5")) f3_add(ea[x], eb[x], ec[x]);
    else if (!strcmp(v, "cantor")) { int a, b; cantor(x, &a, &b); f2_add(a, b); }
    else if (!strcmp(v, "bits")) bits_add(x - 1);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: var VARIANT N [seed] [param]\n"); return 1; }
    V = argv[1]; u64 N = strtoull(argv[2], 0, 10); u64 seed = argc > 3 ? strtoull(argv[3], 0, 10) : 1; PARAM = argc > 4 ? atol(argv[4]) : 2;
    int quiet = getenv("QUIET") != NULL;
    CAP = N + 2 + seed + (u64)(PARAM > 0 ? PARAM : 0);
    if (!strcmp(V, "perm")) CAP += PARAM;
    if (!strcmp(V, "sqf")) { /* need values up to the (N+2)-th squarefree */
        u64 M = 2 * N + 100; sieve(M); sqf = malloc((N + 3) * sizeof(u32)); sqfinv = calloc(M + 1, sizeof(u32)); u64 c = 0;
        for (u64 x = 1; x <= M && c < N + 2; x++) { u32 y = x, ok = 1; while (y > 1) { u32 q = spf[y]; y /= q; if (y % q == 0) { ok = 0; break; } } if (ok) { sqf[++c] = x; sqfinv[x] = c; } }
    } else sieve(!strcmp(V, "div2") ? (CAP + 2) * (u64)PARAM : CAP + 2);
    occ = calloc(CAP + 2, 4); lastv = calloc(CAP + 2, 4); firstv = calloc(CAP + 2, 4);
    for (u64 i = 0; i < CAP + 2; i++) firstv[i] = UINT32_MAX;
    if (!strcmp(V, "le") || !strcmp(V, "ge") || !strcmp(V, "perm") || !strcmp(V, "swap")) { FWN = CAP + 2; fw = calloc(FWN + 1, 4); }
    if (!strcmp(V, "mult") || !strcmp(V, "cop") || !strcmp(V, "gcd")) divcnt = calloc(CAP + 2, 4);
    if (!strcmp(V, "rad")) clsocc = calloc(CAP + 2, 4);
    if (!strcmp(V, "proj")) { clsocc = calloc(CAP + 2, 4); piTab = calloc(CAP + 3, 4); u32 c = 0; for (u64 i = 2; i <= CAP + 2; i++) { if (spf[i] == i) c++; piTab[i] = c; } }
    if (!strcmp(V, "sm3")) gen_smooth(N + seed + 2, 2);
    if (!strcmp(V, "sm5")) gen_smooth(N + seed + 2, 3);
    if (!strcmp(V, "cantor")) { A2 = B2 = (int)sqrt(2.0 * (N + seed + 2)) + 3; f2 = calloc((size_t)(A2 + 1) * (B2 + 1), 4); }
    if (!strcmp(V, "bits")) { int need = 0; while ((1ULL << need) < CAP) need++; if (need < 2 * HB) need = 2 * HB; bitT = calloc((size_t)1 << need, 4); if (need > 2 * HB) { fprintf(stderr, "bits: N too large\n"); return 1; } }
    u64 x = seed; occ[x]++; lastv[x] = 0; firstv[x] = 0; insert(x);
    if (!quiet) printf("variant=%s N=%llu seed=%llu param=%ld\nfirst:", V, (unsigned long long)N, (unsigned long long)seed, PARAM);
    if (!quiet) printf(" %llu", (unsigned long long)x);
    u64 mx = x; u64 ck = 1000, mexp = 1, maxoccv = x; u32 maxocc = 1;
    for (u64 n = 0; n < N; n++) {
        u64 y = count(x, n);
        if (y > CAP) { fprintf(stderr, "cap exceeded y=%llu n=%llu\n", (unsigned long long)y, (unsigned long long)n); return 2; }
        x = y; occ[x]++; lastv[x] = n + 1; if (firstv[x] == UINT32_MAX) firstv[x] = n + 1; insert(x); if (x > mx) mx = x;
        if (occ[x] > maxocc) { maxocc = occ[x]; maxoccv = x; }
        if (n + 1 == ck || n + 1 == 2 * ck || n + 1 == 5 * ck) {
            while (mexp <= CAP && occ[mexp]) mexp++;
            u64 dd = 0; /* distinct below mex.. cheap proxy: */
            fprintf(stderr, "CK %s cls1=%llu n=%llu mex=%llu max=%llu occ3=%u maxocc=%u@%llu cur=%llu\n", V, (unsigned long long)cls1, (unsigned long long)(n + 1), (unsigned long long)mexp, (unsigned long long)mx, occ[3], maxocc, (unsigned long long)maxoccv, (unsigned long long)x);
            (void)dd; if (n + 1 == 5 * ck) ck *= 10;
        }
        if (n < 60 && !quiet) printf(" %llu", (unsigned long long)x);
    }
    u64 D = 0, mex = 1; for (u64 v = 1; v <= CAP; v++) D += occ[v] > 0; while (mex <= CAP && occ[mex]) mex++;
    printf("\n%s N=%llu: distinct=%llu mex=%llu max=%llu zeros=%u last=%llu\n", V, (unsigned long long)N, (unsigned long long)D, (unsigned long long)mex, (unsigned long long)mx, occ[0], (unsigned long long)x);
    if (!strcmp(V, "proj")) printf("class1=%llu frac=%.5f\n", (unsigned long long)cls1, (double)cls1 / (N + 1));
    printf("small v:occ(last):"); for (u64 v = 1; v <= 12; v++) printf(" %llu:%u(%u)", (unsigned long long)v, occ[v], occ[v] ? lastv[v] : 0); printf("\n");
    if (getenv("MISSFILE")) { FILE *mf = fopen(getenv("MISSFILE"), "w"); for (u64 v = 1; v <= CAP; v++) if (occ[v]) fprintf(mf, "%llu %u %u\n", (unsigned long long)v, firstv[v], occ[v]); fclose(mf); }
    printf("missing<=60:"); for (u64 v = 1; v <= 60; v++) if (!occ[v]) printf(" %llu", (unsigned long long)v); printf("\n");
    /* top 5 frequent */
    printf("top:"); for (int t = 0; t < 5; t++) { u64 bv = 0; u32 bo = 0; for (u64 v = 0; v <= CAP; v++) if (occ[v] > bo) { bo = occ[v]; bv = v; } if (!bo) break; printf(" %llu:%u(%u)", (unsigned long long)bv, bo, lastv[bv]); occ[bv] = 0; }
    printf("\n");
    /* missing positive values below 200 */
    return 0;
}
