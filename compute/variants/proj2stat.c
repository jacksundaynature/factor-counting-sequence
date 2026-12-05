/* proj_{2} statistics: class frequencies f_c and transition matrix P(class of next | class of current). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){ long N=atol(argv[1]); uint64_t K[64]={0}; long cnt[64]={0}; long tr[64][64]={{0}};
  int x=0; /* class of a(0)=1 */ cnt[0]=1; for(int c=0;c<64;c++) K[c]=1; /* K[c] = #terms with v2<=c */
  for(long n=0;n<N;n++){ uint64_t y=K[x]; int nx=__builtin_ctzll(y); tr[x][nx]++; for(int c=nx;c<64;c++) K[c]++; cnt[nx]++; x=nx; }
  printf("N=%ld\nclass freq:",N); for(int c=0;c<12;c++) printf(" %d:%.5f",c,(double)cnt[c]/(N+1)); printf("\n");
  for(int c=0;c<8;c++){ long t=0; for(int d=0;d<64;d++) t+=tr[c][d]; printf("from %d (%ld):",c,t); for(int d=0;d<8;d++) printf(" %.4f",t?(double)tr[c][d]/t:0); printf("\n"); }
}
