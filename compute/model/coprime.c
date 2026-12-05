/* coprime.c -- residue statistics of terms and discoveries (notes/06_model.md, Part 1).
 * For each decade [10^k, 10^{k+1}) of n and each primorial q# (q = 2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
 *   frac of terms F(n) coprime to q#, frac of discoveries (first occurrences) coprime to q#,
 *   frac of discoveries that are prime; compared with phi(q#)/q#.
 * Also D(N)/Max(N) and Max(N)/X_f(N)^2 at decade ends.
 * Usage: coprime data.bin N outfile */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define NQ 15
static const int Q[NQ]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage\n");return 1;}
  uint64_t N=strtoull(argv[2],0,10);
  FILE*f=fopen(argv[1],"rb"); FILE*o=fopen(argv[3],"w");
  uint32_t cap=60000000; uint8_t*seen=calloc(cap+1,1);
  uint32_t *spf=calloc(cap+1,4);
  for(uint64_t i=2;i<=cap;i++){ if(spf[i])continue; spf[i]=i; for(uint64_t k=i*i;k<=cap;k+=i) if(!spf[k])spf[k]=i; }
  /* lpf index: smallest prime factor -> position in Q (or NQ if >47) */
  double phi[NQ]; double pr=1; for(int i=0;i<NQ;i++){pr*=1.0-1.0/Q[i]; phi[i]=pr;}
  uint64_t tc[NQ+1],dc[NQ+1],nt=0,nd=0,dp=0;
  memset(tc,0,sizeof tc); memset(dc,0,sizeof dc);
  fprintf(o,"# decade\tclass\tcount");
  for(int i=0;i<NQ;i++) fprintf(o,"\tq%d",Q[i]);
  fprintf(o,"\tfrac_prime\n");
  fprintf(o,"# expected\t-\t-"); for(int i=0;i<NQ;i++) fprintf(o,"\t%.4f",phi[i]); fprintf(o,"\t-\n");
  uint32_t buf[1<<16]; uint64_t n=0; uint64_t dec=10; uint32_t mx=0,xf=1; uint64_t D=0;
  size_t r;
  while(n<=N && (r=fread(buf,4,1<<16,f))>0){
    for(size_t t=0;t<r && n<=N;t++,n++){
      uint32_t v=buf[t];
      if(v>mx)mx=v;
      int disc=0; if(!seen[v]){seen[v]=1;D++;disc=1;}
      if(n>=10 && v>=2){
        /* index of least prime factor among Q */
        uint32_t p=spf[v]; int idx=NQ; for(int i=0;i<NQ;i++) if((uint32_t)Q[i]==p){idx=i;break;}
        /* coprime to q#_i iff lpf > Q[i] iff idx > i */
        tc[idx]++; nt++;
        if(disc){dc[idx]++; nd++; if(spf[v]==v)dp++;}
      }
      if(n+1==dec*10 || n==N){
        while(xf<=cap && seen[xf])xf++;
        const char*nm[2]={"terms","disc"}; uint64_t*cc[2]={tc,dc}; uint64_t tot[2]={nt,nd};
        for(int c=0;c<2;c++){
          fprintf(o,"%llu\t%s\t%llu",(unsigned long long)dec,nm[c],(unsigned long long)tot[c]);
          uint64_t s=0; /* coprime to q#_i : idx>i  -> sum over idx>i */
          for(int i=0;i<NQ;i++){ s=0; for(int j=i+1;j<=NQ;j++) s+=cc[c][j]; fprintf(o,"\t%.4f",tot[c]?(double)s/tot[c]:0); }
          fprintf(o,"\t%.4f\n", c==1&&nd? (double)dp/nd : -1.0);
        }
        fprintf(o,"#END n=%llu D=%llu max=%u Xf=%u D/max=%.4f max/Xf^2=%.3e\n",(unsigned long long)(n+1),(unsigned long long)D,mx,xf,(double)D/mx,(double)mx/((double)xf*xf));
        memset(tc,0,sizeof tc); memset(dc,0,sizeof dc); nt=nd=dp=0; dec*=10;
        fflush(o);
      }
    }
  }
  return 0;
}
