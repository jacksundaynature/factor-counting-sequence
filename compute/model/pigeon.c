/* pigeon.c -- pigeonhole test for windows [N,2N] (notes/06_model.md, Part 3).
 * For N in a list: K = #discoveries in (N,2N]; range R = [X_f(N), max discovery value in window];
 * U = #integers in R unseen at time N; Cmp = #composites among them; also restricted to [X_f(N), 5.3 X_f(N)].
 * usage: pigeon data.bin N1 N2 ... (each 2N <= length) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); fseek(f,0,SEEK_END); uint64_t L=ftell(f)/4; fseek(f,0,SEEK_SET);
  uint32_t*F=malloc(L*4); fread(F,4,L,f);
  uint32_t cap=60000000; uint8_t*cp=calloc(cap+1,1); for(uint64_t i=2;i*i<=cap;i++) if(!cp[i]) for(uint64_t k=i*i;k<=cap;k+=i) cp[k]=1;
  for(int a=2;a<argc;a++){ uint64_t N=strtoull(argv[a],0,10); if(2*N>=L) continue;
    uint8_t*s=calloc(cap+1,1); for(uint64_t n=0;n<=N;n++) s[F[n]]=1;
    uint32_t xf=1; while(s[xf])xf++;
    uint8_t*s2=calloc(cap+1,1); uint64_t K=0,Kp=0; uint32_t mxd=0;
    for(uint64_t n=N+1;n<=2*N;n++){uint32_t v=F[n]; if(!s[v]&&!s2[v]){s2[v]=1;K++; if(!cp[v])Kp++; if(v>mxd)mxd=v;}}
    uint64_t U=0,C=0,U5=0,C5=0; uint32_t e5=(uint32_t)(5.3*xf);
    for(uint32_t y=xf;y<=mxd;y++) if(!s[y]){U++; if(cp[y])C++; if(y<=e5){U5++; if(cp[y])C5++;}}
    printf("N=%llu Xf=%u maxdisc=%u K=%llu (prime %llu) U=%llu C=%llu K/C=%.3f | in [Xf,5.3Xf]: U=%llu C=%llu K/C=%.3f\n",
      (unsigned long long)N,xf,mxd,(unsigned long long)K,(unsigned long long)Kp,(unsigned long long)U,(unsigned long long)C,(double)K/C,(unsigned long long)U5,(unsigned long long)C5,(double)K/C5);
    free(s); free(s2);}
  return 0;}
