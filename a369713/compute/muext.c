// External-memory ("push") Möbius computation on P_k (partitions of k under coarsening), mu(x) := mu(x,(k)).
// Graded by #parts r; single merges are covers. up(x) = {x} ∪ ⋃_{y : y = x with two parts merged} up(y).
// Push form: stream level r-1 from disk (sequential mmap); for each y and each split x of y (one part v -> u, v-u)
// with x in the current chunk of level r, OR up(y)∪{y} into a dense bitset B[x] over levels < r.
// Then mu(x) = -Σ_{z∈B[x]} mu(z), and x is written out in hybrid form: far bitset over levels <= r-D-1,
// sorted list for levels r-D..r-1. RAM: the chunk's dense bitsets (budget MB) + mu + partitions.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
typedef __int128 i128;
static int K, NT=4, D=3; static long BUDGET_MB=4000; static const char *DIR=".";
static long NE=0; static long *lvlStart;
static uint8_t **P; static uint8_t *PL;
static uint64_t HS; static long *ht;
static uint64_t hsh(const uint8_t*p,int l){uint64_t h=1469598103934665603ULL;for(int i=0;i<l;i++){h^=p[i]+1;h*=1099511628211ULL;}h^=(uint64_t)l*0x9E3779B97F4A7C15ULL;return h;}
static long findp(const uint8_t*p,int l){uint64_t h=hsh(p,l)&(HS-1);while(ht[h]>=0){long j=ht[h];if(PL[j]==l&&!memcmp(P[j],p,l))return j;h=(h+1)&(HS-1);}return -1;}
static void insertp(long j){uint64_t h=hsh(P[j],PL[j])&(HS-1);while(ht[h]>=0)h=(h+1)&(HS-1);ht[h]=j;}
static uint8_t cur[256]; static long cnt_only; static int genmode;
static void gen(int rem,int maxp,int len,int r){
  if(len==r){ if(rem==0){ if(genmode==0) cnt_only++; else { P[NE]=malloc(r); memcpy(P[NE],cur,r); PL[NE]=r; NE++; } } return; }
  int left=r-len; if(rem<left) return; int hi=maxp<rem-(left-1)?maxp:rem-(left-1);
  for(int c=hi;c>=1;c--){ if((long)c*left<rem) break; cur[len]=c; gen(rem-c,c,len+1,r);} }
static long lv(int r){ return r<1?0:lvlStart[r]; }
static i128 *mu;
// level file layout per element: far words (farW(r) uint64) then uint32 nn then nn uint32
static long farW(int r){ long e=lv(r-D); return (e+63)/64; }
static long *offPrev; static uint8_t *mapPrev; static size_t mapPrevLen;
static int curR; static long chLo,chHi,W; static uint64_t *B; // B: (chHi-chLo) x W words
static void* push(void*arg){ long t=(long)arg; int r=curR; long yLo=lvlStart[r-1], yHi=lvlStart[r]; long fwy=farW(r-1);
  uint8_t tmp[256];
  for(long y=yLo;y<yHi;y++){ int l=PL[y]; uint8_t*p=P[y]; const uint8_t*rec=mapPrev+offPrev[y-yLo];
    const uint64_t*yfar=(const uint64_t*)rec; uint32_t nn; memcpy(&nn,rec+fwy*8,4); const uint8_t*nl=rec+fwy*8+4;
    for(int a=0;a<l;a++){ if(a>0&&p[a]==p[a-1])continue; int v=p[a];
      for(int u=1;u<=v/2;u++){ int m=0,ins1=0,ins2=0; int big=v-u,sm=u;
        for(int q=0;q<l;q++){ if(q==a)continue; int c=p[q];
          if(!ins1&&c<big){tmp[m++]=big;ins1=1;} if(ins1&&!ins2&&c<sm){tmp[m++]=sm;ins2=1;} tmp[m++]=c; }
        if(!ins1){tmp[m++]=big;ins1=1;} if(!ins2)tmp[m++]=sm;
        long x=findp(tmp,m); if(x<0){fprintf(stderr,"bug split\n");exit(1);}
        if(x<chLo||x>=chHi||(x%NT)!=t) continue;
        uint64_t*bx=B+(x-chLo)*W; for(long w=0;w<fwy;w++) bx[w]|=yfar[w];
        bx[y>>6]|=1ULL<<(y&63);
        for(uint32_t i=0;i<nn;i++){ uint32_t z; memcpy(&z,nl+4*i,4); bx[z>>6]|=1ULL<<(z&63); }
      } } }
  return NULL; }
static void* mucomp(void*arg){ long t=(long)arg;
  for(long x=chLo+t;x<chHi;x+=NT){ uint64_t*bx=B+(x-chLo)*W; i128 s=0;
    for(long w=0;w<W;w++){uint64_t v=bx[w]; while(v){int bt=__builtin_ctzll(v); s+=mu[w*64+bt]; v&=v-1;}}
    mu[x]=-s; }
  return NULL; }
static void p128(FILE*f,i128 v){char b[64];int i=63;b[i]=0;int neg=v<0;if(neg)v=-v;if(!v){fprintf(f,"0");return;}while(v){b[--i]='0'+(int)(v%10);v/=10;}fprintf(f,"%s%s",neg?"-":"",&b[i]);}
int main(int argc,char**argv){ K=atoi(argv[1]); if(argc>2)NT=atoi(argv[2]); if(argc>3)D=atoi(argv[3]); if(argc>4)BUDGET_MB=atol(argv[4]); if(argc>5)DIR=argv[5];
  long tot=0; genmode=0; for(int r=1;r<=K;r++){cnt_only=0;gen(K,K,0,r);tot+=cnt_only;}
  P=malloc(tot*sizeof(uint8_t*)); PL=malloc(tot); lvlStart=malloc((K+2)*8); genmode=1;
  for(int r=1;r<=K;r++){ lvlStart[r]=NE; gen(K,K,0,r);} lvlStart[K+1]=NE;
  HS=1; while(HS<2*(uint64_t)NE)HS<<=1; ht=malloc(HS*8); memset(ht,-1,HS*8); for(long j=0;j<NE;j++)insertp(j);
  mu=calloc(NE,sizeof(i128)); mu[0]=1;
  fprintf(stderr,"k=%d N=%ld D=%d budget=%ldMB\n",K,NE,D,BUDGET_MB);
  char fn[1024];
  // level 1 file: element 0: far words farW(1)=0, nn=0
  snprintf(fn,sizeof fn,"%s/lvl_%d_%d.bin",DIR,K,1); { FILE*f=fopen(fn,"wb"); uint32_t z=0; fwrite(&z,4,1,f); fclose(f); }
  offPrev=malloc(sizeof(long)); offPrev[0]=0;
  for(int r=2;r<=K;r++){ curR=r;
    snprintf(fn,sizeof fn,"%s/lvl_%d_%d.bin",DIR,K,r-1); int fd=open(fn,O_RDONLY); off_t len=lseek(fd,0,SEEK_END);
    mapPrevLen=len; mapPrev=mmap(NULL,len,PROT_READ,MAP_SHARED,fd,0); close(fd); madvise(mapPrev,len,MADV_SEQUENTIAL);
    long xLo=lvlStart[r], xHi=lvlStart[r+1]; long L=xHi-xLo; W=(lvlStart[r]+63)/64; long fwx=farW(r);
    long cs=(BUDGET_MB*1000000L)/(W*8); if(cs<1)cs=1;
    long *offCur=malloc(L*sizeof(long)); long woff=0;
    snprintf(fn,sizeof fn,"%s/lvl_%d_%d.bin",DIR,K,r); FILE*out=fopen(fn,"wb");
    long nearLo=lv(r-D), nearHi=lvlStart[r];
    for(chLo=xLo;chLo<xHi;chLo+=cs){ chHi=chLo+cs<xHi?chLo+cs:xHi; B=calloc((size_t)(chHi-chLo)*W,8); if(!B){fprintf(stderr,"oom\n");return 1;}
      pthread_t th[64]; for(long t=0;t<NT;t++) pthread_create(&th[t],NULL,push,(void*)t); for(long t=0;t<NT;t++) pthread_join(th[t],NULL);
      for(long t=0;t<NT;t++) pthread_create(&th[t],NULL,mucomp,(void*)t); for(long t=0;t<NT;t++) pthread_join(th[t],NULL);
      for(long x=chLo;x<chHi;x++){ uint64_t*bx=B+(x-chLo)*W; offCur[x-xLo]=woff;
        fwrite(bx,8,fwx,out); uint32_t nn=0; long pos=ftell(out); fwrite(&nn,4,1,out);
        for(long z=nearLo;z<nearHi;z++) if(bx[z>>6]>>(z&63)&1){ uint32_t zz=(uint32_t)z; fwrite(&zz,4,1,out); nn++; }
        long end=ftell(out); fseek(out,pos,SEEK_SET); fwrite(&nn,4,1,out); fseek(out,end,SEEK_SET); woff=end; }
      free(B); }
    fclose(out); munmap(mapPrev,mapPrevLen); snprintf(fn,sizeof fn,"%s/lvl_%d_%d.bin",DIR,K,r-1); unlink(fn);
    free(offPrev); offPrev=offCur;
    if(r%5==0) fprintf(stderr,"level %d done (L=%ld, chunk=%ld)\n",r,L,cs);
  }
  snprintf(fn,sizeof fn,"%s/lvl_%d_%d.bin",DIR,K,K); unlink(fn);
  i128 S=0,sg=0,mx=0; long amx=0; for(long j=0;j<NE;j++){ i128 m=mu[j]; i128 a=m<0?-m:m; S+=a; sg+=(PL[j]%2==1)?m:-m; if(a>mx){mx=a;amx=j;} }
  printf("%d ",K); p128(stdout,S); printf(" "); p128(stdout,sg); printf(" "); p128(stdout,mx); printf(" argmax="); for(int i=0;i<PL[amx];i++)printf("%d%s",P[amx][i],i+1<PL[amx]?",":""); printf("\n");
  // dump mu for families
  snprintf(fn,sizeof fn,"%s/mu_%d.txt",DIR,K); FILE*f=fopen(fn,"w"); for(long j=0;j<NE;j++){ for(int i=0;i<PL[j];i++)fprintf(f,"%d%s",P[j][i],i+1<PL[j]?",":""); fprintf(f," "); p128(f,mu[j]); fprintf(f,"\n"); } fclose(f);
  return 0; }
