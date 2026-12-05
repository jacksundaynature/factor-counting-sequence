/* gaps.c -- successor gaps of selected values v on a stored run: distribution of s_{k+1}-s_k.  Usage: gaps F.bin v1 v2 ... */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
static int cmp(const void*a,const void*b){uint32_t x=*(const uint32_t*)a,y=*(const uint32_t*)b;return (x>y)-(x<y);}
int main(int argc,char**argv){int fd=open(argv[1],O_RDONLY);struct stat st;fstat(fd,&st);uint64_t N=st.st_size/4-1;const uint32_t*F=mmap(0,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);
 printf("v\tnum_gaps(second half)\tmean\tsd/mean\tmedian/mean\tq10/mean\tq90/mean\tmax/mean\tP(gap=1)\n");
 for(int a=2;a<argc;a++){uint32_t v=atoi(argv[a]);uint32_t last=0;uint32_t*g=malloc(4*2000000);uint64_t ng=0;
  for(uint64_t n=0;n<N;n++) if(F[n]==v){uint32_t s=F[n+1]; if(last&&n>N/2&&ng<2000000) g[ng++]=s-last; last=s;}
  if(ng<10){printf("%u\t%llu\n",v,(unsigned long long)ng);continue;}
  double mu=0,s2=0,p1=0;for(uint64_t i=0;i<ng;i++){mu+=g[i];if(g[i]==1)p1++;}mu/=ng;for(uint64_t i=0;i<ng;i++)s2+=(g[i]-mu)*(g[i]-mu);
  qsort(g,ng,4,cmp);printf("%u\t%llu\t%.2f\t%.3f\t%.3f\t%.3f\t%.3f\t%.2f\t%.4f\n",v,(unsigned long long)ng,mu,sqrt(s2/ng)/mu,g[ng/2]/mu,g[ng/10]/mu,g[9*ng/10]/mu,g[ng-1]/mu,p1/ng);free(g);}
}
