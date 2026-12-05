/* seed 1^k: times of first value > m*k for m = 2,3,4,5,6,8; also occ(k+1) at those times. Usage: onek2 kmin kmax step */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){int k0=atoi(argv[1]),k1=atoi(argv[2]),st=atoi(argv[3]);
 for(int k=k0;k<=k1;k+=st){ long N=(long)40*k*k+1000; long M=N+k+2; uint32_t*occ=calloc(M+1,4);
  occ[1]=k; long x=1; long n=k-1; int ms[]={2,3,4,5,6,8}; long tt[6]={0}; long mx=1;
  while(n<N){ long s=0; for(long d=1;d*d<=x;d++) if(x%d==0){ s+=occ[d]; if(d*d!=x) s+=occ[x/d]; }
    x=s; n++; occ[x]++; if(x>mx){mx=x; for(int i=0;i<6;i++) if(!tt[i] && x>(long)ms[i]*k) tt[i]=n;} if(tt[5]) break; }
  printf("k=%d",k); for(int i=0;i<6;i++) printf("  >%dk:%ld(%.3fk^2)",ms[i],tt[i],(double)tt[i]/((double)k*k)); printf("  occ(k+1)=%u\n",occ[k+1]); free(occ);} }
