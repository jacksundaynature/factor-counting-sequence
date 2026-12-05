#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); fseek(f,0,SEEK_END); long sz=ftell(f)/4; fseek(f,0,SEEK_SET);
  uint32_t*F=malloc(sz*4); fread(F,4,sz,f);
  uint32_t mx=0; for(long i=0;i<sz;i++) if(F[i]>mx) mx=F[i];
  uint32_t*c=calloc(mx+1,4);
  uint32_t best=0, bestv=0; long viol=0; long firstviol=-1;
  long next=10;
  for(long n=0;n<sz;n++){
    uint32_t v=F[n]; c[v]++;
    if(v>=4 && c[v]>best){best=c[v];bestv=v;}
    if(n>=20 && best>c[3]){ viol++; if(firstviol<0) firstviol=n; }
    if(n==next-1 || n==sz-1){ printf("N=%ld m3=%u m4=%u maxother=%u at v=%u ratio=%.4f\n",n+1,c[3],c[4],best,bestv,(double)best/c[3]); next*=10; }
  }
  printf("violations(n>=20): %ld first %ld\n",viol,firstviol);
}
