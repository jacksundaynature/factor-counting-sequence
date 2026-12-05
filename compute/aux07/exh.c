// Exhaustive search over closed-system states of S={2,3} with total mass M.
// State: o[a][b] >= 0 on classes 2^a 3^b <= B (o[0][0] = A), current point p0 with o[p0] >= 1, p0 != (0,0).
// Step: c = sum_{q <= p} o[q]; p' = (v2(c), v3(c)); stop if p'==(0,0); else o[p']++.
// Survival = number of steps whose landing is not class 1.
// usage: exh M B   (also mode 1-D: exh M B 2  or exh M B 3)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define G 64
static long long o[G][G];
static int na, nb;            // classes with a<na, b<nb and 2^a3^b<=B
static int cls[200][2], ncls;
static int dim;               // 0: {2,3}; 2: {2}; 3: {3}
static long long best[64]; static int bestst[64][200]; static int bestp[64];
static int cnt[200];
static int vv(long long c, int p){int k=0; while(c%p==0){c/=p;k++;} return k;}
static int simulate(int pa, int pb, int cap){
  // o already holds initial state (copied)
  int steps=0;
  while(steps<cap){
    long long c=0;
    for(int i=0;i<=pa;i++) for(int j=0;j<=pb;j++) c+=o[i][j];
    int a=vv(c,2), b=vv(c,3);
    if(dim==2) b=0; if(dim==3) a=0;
    if(a==0&&b==0) return steps;
    if(a>=G||b>=G) return -1;
    o[a][b]++; pa=a; pb=b; steps++;
  }
  return cap;
}
static int M;
static long long tot=0;
static void rec(int k, int left){
  if(k==ncls){
    if(left) return;
    for(int q=0;q<ncls;q++){
      if(cnt[q]==0) continue;
      if(cls[q][0]==0&&cls[q][1]==0) continue;
      memset(o,0,sizeof o);
      for(int r=0;r<ncls;r++) o[cls[r][0]][cls[r][1]]=cnt[r];
      int s=simulate(cls[q][0],cls[q][1],100000);
      tot++;
      if(s>best[M]){best[M]=s; memcpy(bestst[M],cnt,sizeof cnt); bestp[M]=q;}
    }
    return;
  }
  for(int x=0;x<=left;x++){cnt[k]=x; rec(k+1,left-x);}
  cnt[k]=0;
}
int main(int argc,char**argv){
  int Mmax=atoi(argv[1]); long long B=atoll(argv[2]); dim=argc>3?atoi(argv[3]):0;
  ncls=0;
  for(int a=0;a<G;a++){ long long p2=1LL<<a; if(p2>B) break;
    for(int b=0;b<G;b++){ long long s=p2; for(int t=0;t<b;t++) s*=3; if(s>B) break;
      if(dim==2&&b>0) break; if(dim==3&&a>0) break;
      cls[ncls][0]=a; cls[ncls][1]=b; ncls++; }}
  fprintf(stderr,"classes %d\n",ncls);
  for(M=1;M<=Mmax;M++){
    best[M]=-1; tot=0; rec(0,M);
    printf("M=%d states=%lld maxsurv=%lld  state:",M,tot,best[M]);
    for(int r=0;r<ncls;r++) if(bestst[M][r]) printf(" (%d,%d):%d",cls[r][0],cls[r][1],bestst[M][r]);
    printf("  start=(%d,%d)\n",cls[bestp[M]][0],cls[bestp[M]][1]);
    fflush(stdout);
  }
}
