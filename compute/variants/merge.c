/* merge_Y world: class(m) = (g_Y(m), Omega_{>Y}(m)); order (s,k) <= (s',k') iff s | s' and k <= k'.
 * a(n+1) = #{ j <= n : class(a(j)) <= class(a(n)) }.  Large primes (> Y) are merged into one "letter".
 * Y = infinity would be proj_Y; this interpolates between proj_Y (k ignored) and the original (primes distinct).
 * Usage: merge N Y   -> prints renewal statistics (occ of 3; visits to class (1,1) = primes > Y). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32;
static u32 *spf; static int *sidx; static u32 smooth[200000]; static int ns = 0;
#define KMAX 32
static u32 *cls[KMAX];
int main(int argc, char **argv) {
    long N = atol(argv[1]); u32 Y = atoi(argv[2]); long M = N + 2;
    spf = calloc(M + 1, 4);
    for (long i = 2; i <= M; i++) if (!spf[i]) for (long k = i; k <= M; k += i) if (!spf[k]) spf[k] = i;
    sidx = malloc((M + 1) * sizeof(int));
    for (long x = 1; x <= M; x++) { long y = x; while (y > 1 && spf[y] <= Y) y /= spf[y]; sidx[x] = -1; if (y == 1) { sidx[x] = ns; smooth[ns++] = x; } }
    for (int k = 0; k < KMAX; k++) cls[k] = calloc(ns, 4);
    long occ3 = 0, big1 = 0; u32 x = 1; long mx = 1; u32 *occ = calloc(M + 1, 4); occ[1] = 1;
    cls[0][sidx[1]]++;
    long ck = 1000;
    for (long n = 0; n < N; n++) {
        /* class of x */
        u32 s = 1, y = x; int k = 0; while (y > 1) { u32 q = spf[y]; y /= q; if (q <= Y) s *= q; else k++; }
        /* sum over s' | s, k' <= k */
        u32 p[16]; int e[16], np = 0; u32 t = s; while (t > 1) { u32 q = spf[t]; int c = 0; while (t % q == 0) { t /= q; c++; } p[np] = q; e[np] = c; np++; }
        u32 d[4096]; int nd = 1; d[0] = 1;
        for (int i = 0; i < np; i++) { int cur = nd; u32 pk = 1; for (int j = 1; j <= e[i]; j++) { pk *= p[i]; for (int l = 0; l < cur; l++) d[nd++] = d[l] * pk; } }
        long cnt = 0; for (int i = 0; i < nd; i++) { int si = sidx[d[i]]; for (int kk = 0; kk <= k; kk++) cnt += cls[kk][si]; }
        x = (u32)cnt; occ[x]++; if (x > mx) mx = x; if (x == 3) occ3++;
        u32 s2 = 1; y = x; int k2 = 0; while (y > 1) { u32 q = spf[y]; y /= q; if (q <= Y) s2 *= q; else k2++; }
        cls[k2][sidx[s2]]++; if (s2 == 1 && k2 == 1) big1++;
        if (n + 1 == ck || n + 1 == 2 * ck || n + 1 == 5 * ck) { long mex = 1; while (mex <= M && occ[mex]) mex++;
            printf("Y=%u n=%ld occ3=%ld bigprime_visits=%ld mex=%ld max=%ld\n", Y, n + 1, occ3, big1, mex, mx); fflush(stdout); if (n + 1 == 5 * ck) ck *= 10; }
    }
}
