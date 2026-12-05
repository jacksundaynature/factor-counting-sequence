/* dom.c -- test "3 is the most frequent value": for every prefix N, compare occ_N(3) with
 * max_{v>=2, v!=3} occ_N(v).  Records every N at which the runner-up value changes or a
 * violation (occ(v) > occ(3)) happens, and the minimum ratio occ(3)/runner-up over N >= 1000.
 * Also tests the doubling statement D3: between consecutive occurrences of 3 the running
 * maximum at most doubles (reports the largest factor max(after)/max(before) per 3-gap).
 * Usage: dom F.bin outdir
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDONLY); struct stat st; fstat(fd, &st);
    uint64_t N = st.st_size / 4 - 1;
    const uint32_t *F = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    uint32_t V = 0; for (uint64_t i = 0; i <= N; i++) if (F[i] > V) V = F[i];
    uint32_t *occ = calloc(V + 1, 4);
    char b[1024]; snprintf(b, sizeof b, "%s/dominance.tsv", argv[2]);
    FILE *f = fopen(b, "w");
    fprintf(f, "N\tevent\tocc3\trunner_up_v\trunner_up_occ\tratio\n");
    uint32_t ru = 0, ruv = 0; double minratio = 1e9; uint64_t minratio_n = 0, viol = 0;
    uint32_t mx = 0, mx_at_last3 = 1; double worst_double = 0; uint64_t worst_n = 0;
    for (uint64_t n = 0; n <= N; n++) {
        uint32_t x = F[n]; occ[x]++;
        if (x > mx) mx = x;
        if (x == 3) {
            double r = (double)mx / mx_at_last3;
            if (n > 100 && r > worst_double) { worst_double = r; worst_n = n; }
            mx_at_last3 = mx;
        }
        if (x >= 2 && x != 3) {
            if (occ[x] > ru) {
                if (x != ruv) fprintf(f, "%llu\tnew_runner_up\t%u\t%u\t%u\t%.4f\n", (unsigned long long)n, occ[3], x, occ[x], (double)occ[3] / occ[x]);
                ru = occ[x]; ruv = x;
            }
            if (occ[x] > occ[3]) { viol++; if (viol <= 50) fprintf(f, "%llu\tVIOLATION\t%u\t%u\t%u\t%.4f\n", (unsigned long long)n, occ[3], x, occ[x], (double)occ[3] / occ[x]); }
        }
        if (n >= 1000 && ru) { double r = (double)occ[3] / ru; if (r < minratio) { minratio = r; minratio_n = n; } }
    }
    fprintf(f, "# N=%llu violations=%llu min_ratio_occ3/runner_up(N>=1000)=%.4f at N=%llu final_runner_up=%u(%u) occ3=%u\n",
            (unsigned long long)N, (unsigned long long)viol, minratio, (unsigned long long)minratio_n, ruv, ru, occ[3]);
    fprintf(f, "# D3 doubling: largest max(at 3)/max(at previous 3) for n>100: %.4f at n=%llu\n", worst_double, (unsigned long long)worst_n);
    fclose(f);
    return 0;
}
