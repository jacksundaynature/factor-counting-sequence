/* Deterministic cousins: true rule except at the first occurrence of a bulk value y >= T0, where the proper divisors
   are those of a carrier Y: MODE a: Y = k (index of this bulk discovery); b: Y = n (time); c: Y = #distinct values < y
   (approx rank, via count of seen values below y maintained by Fenwick); d: Y = y + (n mod 2). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint32_t *spf,*occ; static uint32_t cap; static int64_t *fw;
static void fadd(uint32_t i){for(;i<=cap;i+=i&-i)fw[i]++;}
static int64_t fsum(uint32_t i){int64_t s=0;for(;i>0;i-=i&-i)s+=fw[i];return s;}
static uint64_t propsum(uint64_t x){ if(x<2) return 0; uint32_t p[20];int e[20],np=0;uint64_t y=x;while(y>1){uint32_t q=spf[y];int c=0;while(y%q==0){y/=q;c++;}p[np]=q;e[np]=c;np++;}
 static uint64_t d[16384];int nd=1;d[0]=1;for(int i=0;i<np;i++){int cur=nd;uint64_t pk=1;for(int k=1;k<=e[i];k++){pk*=p[i];for(int j=0;j<cur;j++)d[nd++]=d[j]*pk;}}
 uint64_t s=0;for(int j=0;j<nd;j++) if(d[j]>1&&d[j]!=x&&d[j]<=cap) s+=occ[d[j]]; return s;}
int main(int argc,char**argv){uint64_t N=strtoull(argv[1],0,10);cap=strtoul(argv[2],0,10);uint32_t T0=strtoul(argv[3],0,10);char mode=argv[4][0];
 uint64_t scap=N+10>cap?N+10:cap; spf=calloc(scap+1,4);for(uint64_t i=2;i<=scap;i++){if(spf[i])continue;spf[i]=i;for(uint64_t k=i*i;k<=scap;k+=i)if(!spf[k])spf[k]=i;}
 occ=calloc(cap+1,4); fw=calloc(cap+1,8); uint32_t cur=1; occ[1]=1; fadd(1); uint64_t next=1000000,mx=0,kdisc=0; uint32_t xf=1;
 for(uint64_t n=0;n<N;n++){ uint64_t c;
   if(n==0) c=1;
   else if(cur>=T0 && occ[cur]==1){ uint64_t Y; kdisc++;
      if(mode=='a') Y=kdisc; else if(mode=='b') Y=n; else if(mode=='c') Y=(uint64_t)fsum(cur-1); else Y=cur+(n&1);
      if(Y>scap) Y=scap;
      c=2+occ[cur]+propsum(Y)-( (Y%cur==0&&cur<Y)?occ[cur]:0 ); }
   else c=2+occ[cur]+propsum(cur);
   if(cur==1&&n>0) c=occ[1]+0; 
   if(c>cap){printf("cap\n");return 1;}
   cur=c; if(occ[cur]==0) fadd(cur); occ[cur]++; if(c>mx)mx=c; while(occ[xf]) xf++;
   if(n+1==next){ printf("N=%llu m3=%u m4/m3=%.3f m5/m3=%.3f m6/m3=%.3f Xf/M=%.2f max/M=%.2f\n",(unsigned long long)next,occ[3],(double)occ[4]/occ[3],(double)occ[5]/occ[3],(double)occ[6]/occ[3],(double)xf/occ[3],(double)mx/occ[3]); next*=10;}
 }}
