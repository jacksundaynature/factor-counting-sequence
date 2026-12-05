/* classify events producing 3 and 4; (k,Q) at time n with v=F(n): k=occ_n(v), Q = proper-divisor(>1) occurrences */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint32_t *spf,*occ;
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); fseek(f,0,SEEK_END); long sz=ftell(f)/4; fseek(f,0,SEEK_SET);
  uint32_t*F=malloc(sz*4); fread(F,4,sz,f); uint32_t M=0; for(long i=0;i<sz;i++) if(F[i]>M)M=F[i]; M+=2;
  spf=calloc(M+1,4); for(uint64_t i=2;i<=M;i++){if(spf[i])continue;spf[i]=i;for(uint64_t k=i*i;k<=M;k+=i)if(!spf[k])spf[k]=i;}
  occ=calloc(M+1,4); uint32_t xf=1; /* first missing */
  long e10=0,e20=0,e11=0,e11d2=0,e11dp=0,e11sq=0,e11big=0,onceprim=0; long next=1000;
  uint8_t *prim=calloc(M+1,1);
  for(long n=0;n+1<sz;n++){
    uint32_t v=F[n]; occ[v]++; if(n<2) continue;
    while(occ[xf]) xf++;
    /* divisors */
    uint32_t p[16];int e[16],np=0;uint32_t y=v;while(y>1){uint32_t q=spf[y];int c=0;while(y%q==0){y/=q;c++;}p[np]=q;e[np]=c;np++;}
    static uint32_t d[8192];int nd=1;d[0]=1;for(int i=0;i<np;i++){int cur=nd;uint32_t pk=1;for(int k=1;k<=e[i];k++){pk*=p[i];for(int j=0;j<cur;j++)d[nd++]=d[j]*pk;}}
    long Q=0; uint32_t lastd=0; for(int j=0;j<nd;j++) if(d[j]>1&&d[j]!=v&&occ[d[j]]){Q+=occ[d[j]];lastd=d[j];}
    long k=occ[v];
    if(k==1&&Q==0){e10++; prim[v]=1; onceprim++;}
    if(k==2&&Q==0){e20++; onceprim--;}
    if(k==2&&prim[v]&&Q>0) onceprim--; /* primitive whose 2nd occurrence was not clean */
    if(k==1&&Q==1){e11++; if(lastd==2)e11d2++; else if(spf[lastd]==lastd)e11dp++; if((uint64_t)lastd*lastd==v)e11sq++; if(v>=2*(uint64_t)xf)e11big++;}
    if(n+1==next){ printf("N=%ld m3=#(1,0)=%ld #(2,0)=%ld #(1,1)=%ld [d=2:%ld d=odd prime:%ld w=d^2:%ld w>=2Xf:%ld] primitive-not-yet-clean-recurred=%ld  m4-m3=%ld Xf=%u\n",next,e10,e20,e11,e11d2,e11dp,e11sq,e11big,onceprim,e20+e11-e10,xf); next*=10;}
  }
}
