/* ktail.c: tail of K(Y) = sum_{d|Y, 3<=d<=DS} occ_N(d)/m3 for random Y (profile from the true prefix at N). usage: ktail data.bin N DS nsamp */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
int main(int c,char**v){uint64_t N=strtoull(v[2],0,10);int DS=atoi(v[3]);int NS=atoi(v[4]);FILE*f=fopen(v[1],"rb");
 double*occ=calloc(DS+1,sizeof(double));uint32_t b[1<<16];uint64_t n=0;size_t r;
 while(n<=N&&(r=fread(b,4,1<<16,f))>0)for(size_t t=0;t<r&&n<=N;t++,n++)if(b[t]<=(uint32_t)DS)occ[b[t]]++;
 double m3=occ[3]; srand(7); double ts[]={1,2,3,4,5,6,8,10,12,15,20,25,30,40}; int nt=14; long cnt[14]={0}; double mean=0;
 for(int i=0;i<NS;i++){ uint64_t Y=((uint64_t)rand()<<31 ^ rand())%1000000000ULL+1000000000ULL; double K=0;
   for(int d=3;d<=DS;d++) if(Y%d==0) K+=occ[d]/m3; mean+=K; for(int j=0;j<nt;j++) if(K>=ts[j]) cnt[j]++; }
 printf("N=%llu DS=%d mean K=%.4f\n",(unsigned long long)N,DS,mean/NS);
 for(int j=0;j<nt;j++){ double p=(double)cnt[j]/NS; printf("P(K>=%g)=%.3e",ts[j],p); if(j>0&&cnt[j]&&cnt[j-1]) printf("  local slope %.2f",log((double)cnt[j]/cnt[j-1])/log(ts[j]/ts[j-1])); printf("\n"); }}
