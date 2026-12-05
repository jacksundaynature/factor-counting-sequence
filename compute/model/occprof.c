/* occprof.c -- multiplicity profile by position x = y / X_f(N) (notes/06_model.md, Part 2, Poisson-blindness test).
 * Reads F(0..N) (uint32), computes occ_N(y) for all y, X_f(N), and for bins of x of width w:
 *   for primes and for composites separately: #integers, seen fraction, mean occ (unseen = 0), var occ,
 *   fraction of seen with occ = 1, P(occ >= k | seen) for k = 2,3,5,10,20,50,100.
 * Usage: occprof data.bin N binwidth out.tsv */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[2],0,10); double w=atof(argv[3]);
  FILE*f=fopen(argv[1],"rb"); uint32_t cap=60000000; uint32_t*occ=calloc(cap+1,4);
  uint32_t buf[1<<16]; uint64_t n=0; size_t r; uint32_t mx=0;
  while(n<=N && (r=fread(buf,4,1<<16,f))>0) for(size_t t=0;t<r&&n<=N;t++,n++){occ[buf[t]]++; if(buf[t]>mx)mx=buf[t];}
  uint32_t xf=1; while(occ[xf])xf++;
  uint8_t*comp=calloc(mx+1,1); for(uint64_t i=2;i*i<=mx;i++) if(!comp[i]) for(uint64_t k=i*i;k<=mx;k+=i) comp[k]=1;
  int nb=(int)((double)mx/xf/w)+2; int K[7]={2,3,5,10,20,50,100};
  double (*A)[2][14]=calloc(nb,sizeof *A); /* [bin][prime?][stat] : 0 cnt,1 seen,2 sum,3 sumsq,4 occ1, 5..11 >=K */
  uint32_t ystart = 100; /* skip tiny values */
  for(uint32_t y=ystart;y<=mx;y++){
    int b=(int)((double)y/xf/w); int pr=!comp[y]; double o=occ[y];
    A[b][pr][0]++; if(o>0){A[b][pr][1]++; if(o==1)A[b][pr][4]++; for(int i=0;i<7;i++) if(o>=K[i]) A[b][pr][5+i]++;}
    A[b][pr][2]+=o; A[b][pr][3]+=o*o;
  }
  FILE*out=fopen(argv[4],"w");
  fprintf(out,"# N=%llu Xf=%u max=%u m3=%u binwidth=%.3f (x = y/Xf)\n",(unsigned long long)N,xf,mx,occ[3],w);
  fprintf(out,"x\tclass\tcount\tseen\tmean\tvar\tP1|seen\tG2\tG3\tG5\tG10\tG20\tG50\tG100\n");
  for(int b=0;b<nb;b++) for(int pr=1;pr>=0;pr--){ double*a=A[b][pr]; if(a[0]<1)continue;
    double m=a[2]/a[0], v=a[3]/a[0]-m*m;
    fprintf(out,"%.3f\t%s\t%.0f\t%.5f\t%.4f\t%.4f\t%.5f",(b+0.5)*w,pr?"prime":"comp",a[0],a[1]/a[0],m,v,a[1]?a[4]/a[1]:0);
    for(int i=0;i<7;i++) fprintf(out,"\t%.5f",a[1]?a[5+i]/a[1]:0); fprintf(out,"\n"); }
  return 0;
}
