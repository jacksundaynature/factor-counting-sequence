/* l6test.c -- independent test of 04 §28 L6 (counter-visit with exceptions) on the true prefix.
 * For every v: #{y in (c_T(v), c_N(v)] : Omega(y) < K} <= P(v) + x(v), and c_N(v)-c_T(v) = h(v)+P(v).
 * usage: l6test data.bin N T K */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
 uint64_t N=strtoull(argv[2],0,10),T=strtoull(argv[3],0,10); int K=atoi(argv[4]);
 FILE*f=fopen(argv[1],"rb"); uint32_t*F=malloc((N+2)*4); fread(F,4,N+2,f);
 uint32_t V=0; for(uint64_t n=0;n<=N+1;n++) if(F[n]>V)V=F[n];
 uint64_t *oT=calloc(V+1,8),*oN=calloc(V+1,8),*x=calloc(V+1,8);
 /* Omega up to N+1 */
 uint64_t Y=N+2; uint8_t*om=calloc(Y+1,1); uint32_t*rem=malloc((Y+1)*4); for(uint64_t i=0;i<=Y;i++)rem[i]=i;
 for(uint64_t p=2;p<=Y;p++) if(rem[p]==p && om[p]==0){ for(uint64_t q=p;q<=Y;q*=p){ for(uint64_t m=q;m<=Y;m+=q){om[m]++; rem[m]/=p;} if(q>Y/p)break;} }
 uint32_t*low=calloc(Y+2,4); for(uint64_t y=1;y<=Y;y++) low[y]=low[y-1]+(om[y]<K && y>=2 ? 1:0);  /* note: y=1 has Omega 0 */
 low[0]=0; /* recompute including y=1 as low (Omega(1)=0<K) */
 for(uint64_t y=1;y<=Y;y++) low[y]=low[y-1]+(om[y]<K?1:0);
 for(uint64_t n=0;n<=N;n++){ if(n<=T) oT[F[n]]++; oN[F[n]]++; }
 for(uint64_t t=T+1;t<=N;t++) if(om[F[t+1]]<K) x[F[t]]++;
 uint64_t *cT=calloc(V+1,8),*cN=calloc(V+1,8),*P=calloc(V+1,8);
 for(uint64_t d=1;d<=V;d++){ uint64_t a=oT[d],b=oN[d]; if(!b)continue; for(uint64_t m=d;m<=V;m+=d){cT[m]+=a;cN[m]+=b; if(d>1&&m>d)P[m]+=b-a;} }
 uint64_t viol=0,idviol=0,nv=0; double maxr=0;
 for(uint64_t v=2;v<=V;v++){ uint64_t h=oN[v]-oT[v]; if(!oN[v])continue; nv++;
   if(cN[v]-cT[v]!=h+P[v]) idviol++;
   uint64_t lo=cT[v],hi=cN[v]; if(hi>Y)hi=Y; uint64_t cnt=low[hi]-low[lo];
   if(cnt>P[v]+x[v]) viol++; }
 printf("N=%llu T=%llu K=%d values=%llu identity violations=%llu L6 violations=%llu\n",(unsigned long long)N,(unsigned long long)T,K,(unsigned long long)nv,(unsigned long long)idviol,(unsigned long long)viol);
}
