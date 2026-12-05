/* seedsim N cap seedvals... : run rule F(n+1)=#{j<=n: F(j)|F(n)} from given prefix; mode via env DOUBLE=k multiplies counts by k, OFFSET adds.
   prints count of primitive first occurrences (no earlier divisor >1) at decades, and multiplicity of smallest values */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint32_t *spf,*occ; static uint32_t cap;
static void sieve(uint32_t M){spf=calloc(M+1,4);for(uint64_t i=2;i<=M;i++){if(spf[i])continue;spf[i]=i;for(uint64_t k=i*i;k<=M;k+=i)if(!spf[k])spf[k]=i;}}
static uint64_t divsum(uint32_t x,int*prim){uint32_t p[16];int e[16],np=0;uint32_t y=x;while(y>1){uint32_t q=spf[y];int c=0;while(y%q==0){y/=q;c++;}p[np]=q;e[np]=c;np++;}
 static uint32_t d[4096];int nd=1;d[0]=1;for(int i=0;i<np;i++){int cur=nd;uint32_t pk=1;for(int k=1;k<=e[i];k++){pk*=p[i];for(int j=0;j<cur;j++)d[nd++]=d[j]*pk;}}
 uint64_t s=0;int pr=1;for(int j=0;j<nd;j++){s+=occ[d[j]]; if(d[j]>1&&d[j]!=x&&occ[d[j]])pr=0;} *prim=pr; return s;}
int main(int argc,char**argv){uint64_t N=strtoull(argv[1],0,10);cap=strtoul(argv[2],0,10);int K=getenv("DOUBLE")?atoi(getenv("DOUBLE")):1;
 sieve(cap);occ=calloc(cap+1,4);int ns=argc-3;uint32_t cur=0;
 for(int i=0;i<ns;i++){cur=strtoul(argv[3+i],0,10);occ[cur]++;}
 uint64_t nprim=0,next=1000,mx=0; uint64_t n=ns; while(next<=n) next*=10;
 for(;n<N;n++){int pr; int isnew=(occ[cur]==1); uint64_t c=divsum(cur,&pr)*K; if(isnew&&pr&&cur>1)nprim++;
   if(c>cap){printf("cap exceeded at n=%llu\n",(unsigned long long)n);return 1;} cur=c;occ[cur]++; if(c>mx)mx=c;
   if(n+1==next){uint64_t best=0,bv=0;for(uint32_t v=2;v<=mx;v++)if(occ[v]>best){best=occ[v];bv=v;}
     printf("N=%llu primitive_firsts=%llu max=%llu mostfreq v=%llu (m=%llu) small:",(unsigned long long)next,(unsigned long long)nprim,(unsigned long long)mx,(unsigned long long)bv,(unsigned long long)best);
     for(int v=2;v<=12;v++)printf(" %u",occ[v]);printf("\n");next*=10;}}
}
