/* proj_S for rule-defined S: compare actual S-free landings with the "generic landing" prediction
   sum_n D(a(n+1)), D(y) = local density of S-free integers in [y/2, 3y/2].
   Usage: proj_pred RULE N   RULE in: odd, gtY (e.g. gt3), mod4_1, mod4_3 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint32_t *spf; static int rule; static long Yp;
static int inS(uint32_t q){ if(rule==1) return q%4==1; if(rule==3) return q%4==3; if(rule==5) return q>2; return q>(uint32_t)Yp; }
int main(int argc,char**argv){ const char*r=argv[1]; long N=atol(argv[2]); long M=N+3;
 if(!strcmp(r,"odd")) rule=5; else if(!strcmp(r,"mod4_1")) rule=1; else if(!strcmp(r,"mod4_3")) rule=3; else {rule=6; Yp=atol(r+2);}
 spf=calloc(M+1,4); for(long i=2;i<=M;i++) if(!spf[i]) for(long j=i;j<=M;j+=i) if(!spf[j]) spf[j]=i;
 uint32_t *g=malloc((M+1)*4); g[1]=1; for(long m=2;m<=M;m++){ uint32_t q=spf[m]; g[m]=g[m/q]*(inS(q)?q:1); }
 /* prefix count of S-free */
 uint32_t *pf=calloc(M+2,4); for(long m=1;m<=M;m++) pf[m]=pf[m-1]+(g[m]==1);
 uint32_t *cls=calloc(M+1,4); cls[1]=1; uint32_t x=1; double pred=0; long act=1; long ck=10000;
 static uint32_t d[1<<14];
 for(long n=0;n<N;n++){ uint32_t s=g[x]; /* divisors of s */ int nd=1; d[0]=1; uint32_t t=s;
   while(t>1){ uint32_t q=spf[t]; int e=0; while(t%q==0){t/=q;e++;} int cur=nd; uint32_t pk=1; for(int k=1;k<=e;k++){pk*=q; for(int i=0;i<cur;i++) d[nd++]=d[i]*pk;} }
   long c=0; for(int i=0;i<nd;i++) c+=cls[d[i]]; x=c; cls[g[x]]++; if(g[x]==1) act++;
   long lo=x/2, hi=(3*x)/2; if(hi>M) hi=M; if(lo<1) lo=1; pred+= (double)(pf[hi]-pf[lo-1])/(hi-lo+1);
   if(n+1==ck){ printf("%s N=%ld actual=%ld predicted=%.0f ratio=%.3f\n",r,n+1,act,pred,act/pred); ck*=10; } }
}
