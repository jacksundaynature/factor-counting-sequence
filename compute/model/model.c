/* model.c -- perturbed factor-counting sequences (notes/06_model.md, Part 2).
 *
 * Exact rule: c = #{j<=n : F(j) | F(n)}.  Perturbation (randomised landing):
 *   scope 'D': if c is unseen and c > X_f(n)  (a discovery away from the first missing integer)
 *   scope 'F': if c > X_f(n)                  (every landing above the frontier, seen or not)
 *   scope 'A': if c > a*X_f(n)                (every landing above a fraction a of the frontier)
 * with probability eta the landing is replaced by W, uniform among the UNSEEN integers of [c, c+h(c))
 * (scope D) or among ALL integers of [c, c+h(c)) (scopes F, A);  h(c) = max(1, floor(theta*c)),
 * or h(c) = ceil(c^0.525) if theta < 0.
 * Otherwise F(n+1) = c.  scope 'X' = exact sequence.
 * Usage: model N scope eta theta a seed cap outprefix
 * Output: outprefix.ck (checkpoints), outprefix.end (profile, G(k), landing law).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint32_t *spf,*occ; static uint32_t cap;
static uint64_t s[4];
static inline uint64_t rotl(const uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static uint64_t rnd(void){const uint64_t r=rotl(s[1]*5,7)*9;const uint64_t t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static double unif(void){return (rnd()>>11)*0x1.0p-53;}
static void sieve(uint32_t M){spf=calloc((size_t)M+1,4);for(uint64_t i=2;i<=M;i++){if(spf[i])continue;spf[i]=i;if(i*i<=M)for(uint64_t k=i*i;k<=M;k+=i)if(!spf[k])spf[k]=i;}}
static uint64_t divsum(uint32_t x){uint32_t p[16];int e[16];int np=0;while(x>1){uint32_t q=spf[x];int c=0;while(x%q==0){x/=q;c++;}p[np]=q;e[np]=c;np++;}
 uint32_t d[4096];int nd=1;d[0]=1;for(int i=0;i<np;i++){int cur=nd;uint32_t pk=1;for(int k=1;k<=e[i];k++){pk*=p[i];for(int j=0;j<cur;j++)d[nd++]=d[j]*pk;}}
 uint64_t t=0;for(int j=0;j<nd;j++)t+=occ[d[j]];return t;}
int main(int argc,char**argv){
 if(argc<9){fprintf(stderr,"usage: model N scope eta theta a seed cap outprefix\n");return 1;}
 uint64_t N=strtoull(argv[1],0,10); char scope=argv[2][0]; double eta=atof(argv[3]),theta=atof(argv[4]),a=atof(argv[5]);
 uint64_t seed=strtoull(argv[6],0,10); cap=(uint32_t)strtoull(argv[7],0,10); const char*pre=argv[8];
 s[0]=seed*0x9E3779B97F4A7C15ULL+1;s[1]=0xBF58476D1CE4E5B9ULL^seed;s[2]=0x94D049BB133111EBULL;s[3]=12345+seed;for(int i=0;i<20;i++)rnd();
 sieve(cap); occ=calloc(cap+2,4);
 char fn[512]; snprintf(fn,512,"%s.ck",pre); FILE*ck=fopen(fn,"w");
 fprintf(ck,"N\tm3\tXf\tmax\tD\tc4\tc5\tc6\tc10\tdisc_frac_rho2\tdisc_frac_prime\tnrand\tgap3_cv\n");
 occ[1]=1; uint32_t cur=1,mx=1,xf=2; uint64_t D=1, nrand=0;
 /* landing stats for discoveries in the current decade */
 uint64_t dn=0,d2=0,dpr=0; uint64_t last3=0; double g1=0,g2=0; uint64_t gn=0;
 uint64_t nextck=1000;
 for(uint64_t n=0;n<N;n++){
  uint64_t c=divsum(cur);
  while(xf<=cap && occ[xf]) xf++;
  uint64_t w=c; int pert=0;
  if(scope=='D') pert=(c>xf && occ[c]==0);
  else if(scope=='F') pert=(c>xf);
  else if(scope=='A') pert=((double)c>a*xf);
  if(pert && eta<1.0 && unif()>=eta) pert=0;
  if(pert){
   uint64_t h = theta<0 ? (uint64_t)ceil(pow((double)c,0.525)) : (uint64_t)floor(theta*(double)c); if(h<1)h=1;
   if(scope=='D'){ /* uniform among unseen integers in [c,c+h); c itself is unseen */
     int ok=0; for(int t=0;t<64;t++){uint64_t u=c+(uint64_t)(unif()*h); if(u<=cap && occ[u]==0){w=u;ok=1;break;}}
     if(!ok){ /* exact: count unseen and pick */ uint64_t cnt=0; for(uint64_t u=c;u<c+h&&u<=cap;u++) if(!occ[u])cnt++; uint64_t k=(uint64_t)(unif()*cnt); for(uint64_t u=c;u<c+h&&u<=cap;u++) if(!occ[u]){ if(k==0){w=u;break;} k--; } }
   } else { w=c+(uint64_t)(unif()*h); }
   nrand++;
  }
  if(w>cap){fprintf(stderr,"cap exceeded at n=%llu\n",(unsigned long long)n);return 3;}
  int disc=(occ[w]==0);
  if(disc){D++; dn++; if((double)w>=2.0*xf)d2++; if(spf[w]==w)dpr++;}
  occ[w]++; cur=(uint32_t)w; if(w>mx)mx=(uint32_t)w;
  if(w==3){ if(last3 && n+1>=nextck/2){double g=(double)(n+1-last3); g1+=g; g2+=g*g; gn++;} last3=n+1; }
  if(n+1==nextck){
   while(xf<=cap && occ[xf]) xf++;
   double m3=occ[3]; double mean=gn?g1/gn:0, var=gn?g2/gn-mean*mean:0;
   fprintf(ck,"%llu\t%u\t%u\t%u\t%llu\t%.4f\t%.4f\t%.4f\t%.4f\t%.4f\t%.4f\t%llu\t%.3f\n",(unsigned long long)(n+1),occ[3],xf,mx,(unsigned long long)D,
     occ[4]/m3,occ[5]/m3,occ[6]/m3,occ[10]/m3, dn?(double)d2/dn:0, dn?(double)dpr/dn:0,(unsigned long long)nrand, mean>0?sqrt(var)/mean:0);
   fflush(ck); dn=d2=dpr=0; g1=g2=0; gn=0;
   nextck = (nextck%3==0)? nextck/3*10 : nextck*3; /* 1e3,3e3,1e4,3e4,... */
  }
 }
 snprintf(fn,512,"%s.end",pre); FILE*e=fopen(fn,"w");
 double m3=occ[3];
 fprintf(e,"# profile m(v)/m(3), v=4..12,20,50,100\n");
 int vs[]={4,5,6,7,8,9,10,11,12,20,50,100}; for(int i=0;i<12;i++) fprintf(e,"c(%d)\t%.4f\n",vs[i],occ[vs[i]]/m3);
 /* G(k) over primes seen */
 uint64_t T[8]={0}; int ks[8]={1,2,3,5,10,20,50,100};
 for(uint32_t v=2;v<=mx;v++) if(spf[v]==v && occ[v]) for(int i=0;i<8;i++) if(occ[v]>=(uint32_t)ks[i]) T[i]++;
 fprintf(e,"# G(k)=T_k/T_1 (primes)\n"); for(int i=0;i<8;i++) fprintf(e,"G(%d)\t%.4f\n",ks[i],(double)T[i]/T[0]);
 fprintf(e,"primes_seen\t%llu\nm3\t%u\nN\t%llu\n",(unsigned long long)T[0],occ[3],(unsigned long long)N);
 fclose(e); return 0;
}
