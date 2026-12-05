/* poisson.c -- Poisson-blindness tests (notes/06_model.md, Part 2).
 * occ_N(y) for all y; x = y/X_f(N).  Fine bins of width w:
 *  hist.tsv : per bin, #integers with occ = 0..30 (all integers y >= 100), and the same for primes only.
 *  pair.tsv : for y in bins of x, joint seen status of (y, 2y) and of (y, y+1): counts n00,n01,n10,n11.
 * Usage: poisson data.bin N w outprefix */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[2],0,10); double w=atof(argv[3]); const char*pre=argv[4];
  FILE*f=fopen(argv[1],"rb"); uint32_t cap=60000000; uint32_t*occ=calloc(cap+2,4);
  uint32_t buf[1<<16]; uint64_t n=0; size_t r; uint32_t mx=0;
  while(n<=N && (r=fread(buf,4,1<<16,f))>0) for(size_t t=0;t<r&&n<=N;t++,n++){occ[buf[t]]++; if(buf[t]>mx)mx=buf[t];}
  uint32_t xf=1; while(occ[xf])xf++;
  uint8_t*comp=calloc(mx+2,1); for(uint64_t i=2;i*i<=mx;i++) if(!comp[i]) for(uint64_t k=i*i;k<=mx;k+=i) comp[k]=1;
  int nb=(int)((double)mx/xf/w)+2; const int H=31;
  uint64_t *ha=calloc((size_t)nb*H,8),*hp=calloc((size_t)nb*H,8);
  uint64_t *pr2=calloc((size_t)nb*4,8),*pr1=calloc((size_t)nb*4,8);
  for(uint32_t y=100;y<=mx;y++){int b=(int)((double)y/xf/w); uint32_t o=occ[y]; if(o>=(uint32_t)H)o=H-1;
    ha[(size_t)b*H+o]++; if(!comp[y]) hp[(size_t)b*H+o]++;
    if(2ULL*y<=mx){int s=(occ[y]>0)*2+(occ[2*y]>0); pr2[(size_t)b*4+s]++;}
    if(y+1<=mx){int s=(occ[y]>0)*2+(occ[y+1]>0); pr1[(size_t)b*4+s]++;}
  }
  char fn[512]; snprintf(fn,512,"%s_hist.tsv",pre); FILE*o=fopen(fn,"w");
  fprintf(o,"# N=%llu Xf=%u max=%u w=%.4f ; columns: x class count h0..h30\n",(unsigned long long)N,xf,mx,w);
  for(int b=0;b<nb;b++) for(int c=0;c<2;c++){ uint64_t*h=c?hp:ha; uint64_t s=0; for(int k=0;k<H;k++)s+=h[(size_t)b*H+k]; if(!s)continue;
    fprintf(o,"%.4f\t%s\t%llu",(b+0.5)*w,c?"prime":"all",(unsigned long long)s); for(int k=0;k<H;k++) fprintf(o,"\t%llu",(unsigned long long)h[(size_t)b*H+k]); fprintf(o,"\n"); }
  fclose(o);
  snprintf(fn,512,"%s_pair.tsv",pre); o=fopen(fn,"w");
  fprintf(o,"x\tpair\tn00\tn01\tn10\tn11\n");
  for(int b=0;b<nb;b++){ uint64_t*a=pr2+(size_t)b*4,*c=pr1+(size_t)b*4;
    if(a[0]+a[1]+a[2]+a[3]) fprintf(o,"%.4f\ty,2y\t%llu\t%llu\t%llu\t%llu\n",(b+0.5)*w,(unsigned long long)a[0],(unsigned long long)a[1],(unsigned long long)a[2],(unsigned long long)a[3]);
    if(c[0]+c[1]+c[2]+c[3]) fprintf(o,"%.4f\ty,y+1\t%llu\t%llu\t%llu\t%llu\n",(b+0.5)*w,(unsigned long long)c[0],(unsigned long long)c[1],(unsigned long long)c[2],(unsigned long long)c[3]);}
  fclose(o); return 0;
}
