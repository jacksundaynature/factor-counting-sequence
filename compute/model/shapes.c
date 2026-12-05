/* shapes.c -- clean "a*p" discoveries (notes/06_model.md §1.6): first occurrence of w = a*p (p prime, p not dividing a)
 * such that no a'*p with a' | a, a' < a has occurred. Its successor is M_n(a)+1 (checked).  Counts per a <= 12 by decade.
 * usage: shapes data.bin N */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
 uint64_t N=strtoull(argv[2],0,10); FILE*f=fopen(argv[1],"rb"); uint32_t*F=malloc((N+2)*4); fread(F,4,N+2,f);
 uint32_t cap=30000000; uint32_t*occ=calloc(cap+1,4); uint8_t*cp=calloc(cap+1,1);
 for(uint64_t i=2;i*i<=cap;i++) if(!cp[i]) for(uint64_t k=i*i;k<=cap;k+=i) cp[k]=1;
 uint64_t cnt[13][12]={{0}}, bad=0, tot=0; uint64_t m3dec[12]={0};
 int dec=0; uint64_t nextd=10;
 for(uint64_t n=0;n<=N;n++){
   uint32_t w=F[n];
   if(n>=10 && occ[w]==0){
     for(uint32_t a=1;a<=12;a++){ if(w%a) continue; uint32_t p=w/a; if(p<=a||p<2||cp[p]||a%p==0) continue;
       int clean=1; for(uint32_t d=1;d<a;d++) if(a%d==0 && occ[d*p]) {clean=0;break;}
       if(!clean) continue;
       cnt[a][dec]++; tot++;
       /* successor check: M(a)+1 where M(a) includes the counts at time n (before this occurrence), +1 for w itself */
       uint64_t M=0; for(uint32_t d=1;d<=a;d++) if(a%d==0) M+=occ[d];
       if(n+1<=N && F[n+1]!=M+1) bad++;
     }
   }
   occ[w]++;
   if(n+1==nextd){ m3dec[dec]=occ[3]; dec++; nextd*=10; }
 }
 printf("successor check: %llu events, %llu mismatches\n",(unsigned long long)tot,(unsigned long long)bad);
 printf("a");
 for(int d=0;d<dec;d++) printf("\t<=1e%d",d+1); printf("\n");
 for(int a=1;a<=12;a++){ printf("%d",a); uint64_t c=0; for(int d=0;d<dec;d++){c+=cnt[a][d]; printf("\t%llu",(unsigned long long)c);} printf("\n"); }
 printf("m3"); for(int d=0;d<dec;d++) printf("\t%llu",(unsigned long long)m3dec[d]); printf("\n");
 return 0;}
