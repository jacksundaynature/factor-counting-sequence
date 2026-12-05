/* seenprimes.c: largest prime value and theta = sum log p over primes seen, at N. usage: seenprimes data.bin N */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
int main(int c,char**v){uint64_t N=strtoull(v[2],0,10);FILE*f=fopen(v[1],"rb");uint32_t cap=60000000;uint8_t*s=calloc(cap+1,1);
uint32_t b[1<<16];uint64_t n=0;size_t r;uint32_t mx=0;while(n<=N&&(r=fread(b,4,1<<16,f))>0)for(size_t t=0;t<r&&n<=N;t++,n++){s[b[t]]=1;if(b[t]>mx)mx=b[t];}
uint8_t*cp=calloc(mx+1,1);for(uint64_t i=2;i*i<=mx;i++)if(!cp[i])for(uint64_t k=i*i;k<=mx;k+=i)cp[k]=1;
double th=0;uint64_t np=0;uint32_t lp=0;double lpm=0;for(uint32_t y=2;y<=mx;y++)if(!cp[y]&&s[y]){th+=log(y);np++;lp=y;lpm+=log(1-1.0/y);}
printf("N=%llu primes_seen=%llu largest_prime_value=%u theta=%.4e log10(P)>=%.4e prod(1-1/p)=%.5f\n",(unsigned long long)N,(unsigned long long)np,lp,th,th/log(10),exp(lpm));}
