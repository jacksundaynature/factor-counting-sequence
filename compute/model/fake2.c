/* fake.c -- "conspiracy" fake world (notes/06_model.md §2.5): the exact rule, except that from time T on every landing
 * that would create a NEW MINIMAL VALUE (an unseen integer c none of whose divisors d, 1<d<c, has occurred) is moved to
 * the least integer w > c that is unseen and has an occurred divisor d with 1<d<w.  By Thm 1.1 this is exactly what a
 * counterexample must look like after T (M frozen).  Records interventions and the shape of the world.
 * usage: fake N T cap outprefix */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint32_t *spf,*occ; static uint32_t cap;
static void sieve(uint32_t M){spf=calloc((size_t)M+1,4);for(uint64_t i=2;i<=M;i++){if(spf[i])continue;spf[i]=i;if(i*i<=M)for(uint64_t k=i*i;k<=M;k+=i)if(!spf[k])spf[k]=i;}}
static int nd; static uint32_t dv[8192];
static void divs(uint32_t x){uint32_t p[16];int e[16];int np=0;while(x>1){uint32_t q=spf[x];int c=0;while(x%q==0){x/=q;c++;}p[np]=q;e[np]=c;np++;}
 nd=1;dv[0]=1;for(int i=0;i<np;i++){int cur=nd;uint32_t pk=1;for(int k=1;k<=e[i];k++){pk*=p[i];for(int j=0;j<cur;j++)dv[nd++]=dv[j]*pk;}}}
static uint64_t divsum(uint32_t x){divs(x);uint64_t t=0;for(int j=0;j<nd;j++)t+=occ[dv[j]];return t;}
static uint64_t Q(uint32_t x){divs(x);uint64_t t=0;for(int j=0;j<nd;j++) if(dv[j]>1&&dv[j]<x) t+=occ[dv[j]];return t;}
static int omega_(uint32_t x){int c=0;while(x>1){x/=spf[x];c++;}return c;}
int main(int argc,char**argv){
 uint64_t N=strtoull(argv[1],0,10),T=strtoull(argv[2],0,10); cap=(uint32_t)strtoull(argv[3],0,10); const char*pre=argv[4];
 sieve(cap); occ=calloc(cap+2,4);
 char fn[512]; snprintf(fn,512,"%s.ck",pre); FILE*ck=fopen(fn,"w");
 fprintf(ck,"N\tm3\tXf\tmax\tD\tinterv_in_window\tdisc_in_window\tmin_F_window\tmeanOmega_window\tfrac_le_100_window\tmean_F_window\tmedian_shift\n");
 occ[1]=1; uint32_t cur=1,mx=1,xf=2; uint64_t D=1,iv=0,dw=0; uint64_t nextck=1000; uint32_t mn=0xffffffff; double so=0,sf=0; uint64_t sw=0,le100=0;
 for(uint64_t n=0;n<N;n++){
  uint64_t c=divsum(cur); while(xf<=cap&&occ[xf])xf++;
  uint64_t w=c;
  if(n>=T && occ[c]==0 && Q((uint32_t)c)==0){ /* would be a new minimal value */
    w=c+1; while(w<=cap && (occ[w] || Q((uint32_t)w)==0)) w++; iv++; }
  if(w>cap){fprintf(stderr,"cap at %llu\n",(unsigned long long)n);return 3;}
  if(!occ[w]){D++;dw++;}
  occ[w]++; cur=(uint32_t)w; if(getenv("FAKE_OUT")){static FILE*fo=0; if(!fo){fo=fopen(getenv("FAKE_OUT"),"wb"); uint32_t one=1; fwrite(&one,4,1,fo);} fwrite(&cur,4,1,fo); if(n+1==N) fflush(fo);} if(w>mx)mx=(uint32_t)w;
  if(n+1>=nextck/2){ if(w<mn)mn=(uint32_t)w; so+=omega_((uint32_t)w); sf+=w; sw++; if(w<=100)le100++; }
  if(n+1==nextck){ while(xf<=cap&&occ[xf])xf++;
   fprintf(ck,"%llu\t%u\t%u\t%u\t%llu\t%llu\t%llu\t%u\t%.3f\t%.4f\t%.0f\n",(unsigned long long)(n+1),occ[3],xf,mx,(unsigned long long)D,(unsigned long long)iv,(unsigned long long)dw,mn,so/sw,(double)le100/sw,sf/sw);
   fflush(ck); iv=0; dw=0; mn=0xffffffff; so=sf=0; sw=le100=0;
   nextck=(nextck%3==0)?nextck/3*10:nextck*3; }
 }
 /* final: small-value multiplicities */
 snprintf(fn,512,"%s.end",pre); FILE*e=fopen(fn,"w"); for(int v=1;v<=40;v++) fprintf(e,"%d\t%u\n",v,occ[v]); fclose(e);
 return 0;}
