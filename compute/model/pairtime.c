/* pairtime.c -- blindness at pair level: for y in bins of x=y/X_f(N), fraction with first(2y) < first(y)
 * ("2y before y", the E11 timing), and fraction with 2y's first occurrence when occ(y)=1 (A(1,1) timing),
 * for primes y and for odd composites y.  usage: pairtime data.bin N */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
 uint64_t N=strtoull(argv[2],0,10); FILE*f=fopen(argv[1],"rb"); uint32_t cap=60000000;
 uint32_t*first=calloc(cap+1,4),*second=calloc(cap+1,4),*occ=calloc(cap+1,4); /* times+1 */
 uint32_t buf[1<<16]; uint64_t n=0; size_t r; uint32_t mx=0;
 while(n<=N&&(r=fread(buf,4,1<<16,f))>0) for(size_t t=0;t<r&&n<=N;t++,n++){uint32_t v=buf[t]; occ[v]++; if(occ[v]==1)first[v]=n+1; else if(occ[v]==2)second[v]=n+1; if(v>mx)mx=v;}
 uint32_t xf=1; while(occ[xf])xf++;
 uint8_t*cp=calloc(mx+1,1); for(uint64_t i=2;i*i<=mx;i++) if(!cp[i]) for(uint64_t k=i*i;k<=mx;k+=i) cp[k]=1;
 const double w=0.25; int nb=24; double A[24][2][4]={{{0}}};
 for(uint32_t y=1001;2ULL*y<=mx;y+=2){ int b=(int)((double)y/xf/w); if(b>=nb)continue; int pr=!cp[y];
   double*a=A[b][pr]; a[0]++;
   uint32_t f2=first[2*y], fy=first[y], sy=second[y];
   if(f2 && (!fy || f2<fy)) a[1]++;                       /* E11 timing */
   if(f2 && fy && f2>fy && (!sy || f2<sy)) a[2]++;         /* 2y first when occ(y)=1 */
   if(fy) a[3]++;                                          /* y seen */
 }
 printf("# N=%llu Xf=%u ; per bin: n, P(2y before y), P(2y first while occ(y)=1), P(y seen)  [primes | odd composites]\n",(unsigned long long)N,xf);
 for(int b=0;b<nb;b++){ double*p=A[b][1],*c=A[b][0]; if(p[0]<100)continue;
   printf("%.3f\t%6.0f %.5f %.5f %.4f | %7.0f %.5f %.5f %.4f\n",(b+0.5)*w,p[0],p[1]/p[0],p[2]/p[0],p[3]/p[0],c[0],c[1]/c[0],c[2]/c[0],c[3]/c[0]); }
 return 0;}
