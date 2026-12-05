/* occdump.c: occ_N(v) for all v (uint32) -> out file. usage: occdump data.bin N out.bin */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**v){uint64_t N=strtoull(v[2],0,10);FILE*f=fopen(v[1],"rb");uint32_t cap=60000000;uint32_t*o=calloc(cap+1,4);
uint32_t b[1<<16];uint64_t n=0;size_t r;uint32_t mx=0;while(n<=N&&(r=fread(b,4,1<<16,f))>0)for(size_t t=0;t<r&&n<=N;t++,n++){o[b[t]]++;if(b[t]>mx)mx=b[t];}
FILE*g=fopen(v[3],"wb");fwrite(o,4,mx+1,g);fclose(g);printf("max=%u\n",mx);}
