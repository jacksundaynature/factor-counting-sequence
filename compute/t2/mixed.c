/* Randomized surrogate: exact rule for terms y < T0; for bulk terms y >= T0 the proper divisors are
   those of a random integer Y in [y(1-eps), y(1+eps)] (own occurrences of y kept):
   F(n+1) = 2 + occ(y) + sum_{d|Y, 1<d<Y} occ(d).  Tests whether bulk arithmetic correlations matter. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint32_t *spf,*occ;
static uint64_t rs=88172645463325252ULL; static uint64_t xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static uint64_t propsum(uint32_t x){uint32_t p[16];int e[16],np=0;uint32_t y=x;while(y>1){uint32_t q=spf[y];int c=0;while(y%q==0){y/=q;c++;}p[np]=q;e[np]=c;np++;}
 static uint32_t d[8192];int nd=1;d[0]=1;for(int i=0;i<np;i++){int cur=nd;uint32_t pk=1;for(int k=1;k<=e[i];k++){pk*=p[i];for(int j=0;j<cur;j++)d[nd++]=d[j]*pk;}}
 uint64_t s=0;for(int j=0;j<nd;j++) if(d[j]>1&&d[j]!=x) s+=occ[d[j]]; return s;}
int MODE=0;
int main(int argc,char**argv){ MODE=argc>5?atoi(argv[5]):0;uint64_t N=strtoull(argv[1],0,10);uint32_t cap=strtoul(argv[2],0,10);uint32_t T0=strtoul(argv[3],0,10);double eps=atof(argv[4]);
 spf=calloc(cap+1,4);for(uint64_t i=2;i<=cap;i++){if(spf[i])continue;spf[i]=i;for(uint64_t k=i*i;k<=cap;k+=i)if(!spf[k])spf[k]=i;}
 occ=calloc(cap+1,4); uint32_t cur=1; occ[1]=1; uint64_t next=1000,mx=0; uint32_t xf=1;
 for(uint64_t n=0;n<N;n++){ uint64_t c;
   if(cur<=1) c=occ[1]; else if(cur<T0) c=2+occ[cur]+propsum(cur);
   else if((MODE==0)||(MODE==1&&occ[cur]==1)||(MODE==2&&occ[cur]>1)) { uint32_t Y; do{ double u=(xr()>>11)*(1.0/9007199254740992.0); Y=(uint32_t)(cur*(1-eps+2*eps*u)); }while(Y<2||Y>cap);
          c=2+occ[cur]+propsum(Y); }
   else c=2+occ[cur]+propsum(cur);
   if(cur==1) c=occ[1]; /* F(1)=1 from F(0)=1, F(2)=2 */
   if(c>cap){printf("cap\n");return 1;}
   cur=c; occ[cur]++; if(c>mx)mx=c; while(occ[xf]) xf++;
   if(n+1==next){ printf("N=%llu m3=%u m4/m3=%.3f m5/m3=%.3f m6/m3=%.3f Xf/M=%.2f max/M=%.2f\n",(unsigned long long)next,occ[3],(double)occ[4]/occ[3],(double)occ[5]/occ[3],(double)occ[6]/occ[3],(double)xf/occ[3],(double)mx/occ[3]); next*=10;}
 }}
