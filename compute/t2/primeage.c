/* For each prime value p: discovery time t, X_f at t, total occurrences by N, and times of 2nd occurrence */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); fseek(f,0,SEEK_END); long sz=ftell(f)/4; fseek(f,0,SEEK_SET);
  uint32_t*F=malloc(sz*4); fread(F,4,sz,f); uint32_t M=0; for(long i=0;i<sz;i++) if(F[i]>M)M=F[i]; M+=2;
  uint8_t*comp=calloc(M+1,1); for(uint64_t i=2;i*i<=M;i++) if(!comp[i]) for(uint64_t k=i*i;k<=M;k+=i) comp[k]=1;
  uint32_t*occ=calloc(M+1,4); uint32_t*t1=calloc(M+1,4); uint32_t*xf1=calloc(M+1,4); uint32_t*t2=calloc(M+1,4);
  uint32_t xf=1;
  for(long n=0;n<sz;n++){ uint32_t v=F[n]; occ[v]++; if(occ[v]==1){t1[v]=n; xf1[v]=xf;} if(occ[v]==2) t2[v]=n; while(occ[xf]) xf++; }
  /* print X_f at checkpoints */
  FILE*o=fopen(argv[2],"w");
  for(uint32_t p=2;p<M;p++) if(!comp[p]&&occ[p]) fprintf(o,"%u %u %u %u %u\n",p,t1[p],xf1[p],occ[p],t2[p]);
  fclose(o); fprintf(stderr,"final xf %u N %ld\n",xf,sz-1);
}
