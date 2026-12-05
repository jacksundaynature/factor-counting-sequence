// Hill-climb max survival of the closed proj_{2,3} system under a mass budget Mmax.
// usage: climb Mmax iters seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define G 48
typedef long long ll;
static ll o[G][G], cur[G][G], bestst[G][G];
static int vv(ll c,int p){int k=0; while(c%p==0){c/=p;k++;} return k;}
static int sim(ll (*st)[G], int pa,int pb){
  memcpy(o,st,sizeof o); int n=0;
  while(n<100000){ ll c=0; for(int i=0;i<=pa;i++) for(int j=0;j<=pb;j++) c+=o[i][j];
    int a=vv(c,2),b=vv(c,3); if(a==0&&b==0) return n; if(a>=G||b>=G) return n; o[a][b]++; pa=a; pb=b; n++; }
  return n;
}
static ll mass(ll (*st)[G]){ll m=0; for(int i=0;i<G;i++)for(int j=0;j<G;j++) m+=st[i][j]; return m;}
int main(int argc,char**argv){
  ll Mmax=atoll(argv[1]); long iters=atol(argv[2]); srand(atoi(argv[3]));
  int A=12,Bb=8; // support box
  memset(cur,0,sizeof cur); cur[1][0]=1; int pa=1,pb=0; int best=sim(cur,pa,pb), bpa=pa,bpb=pb;
  ll trial[G][G];
  for(long it=0;it<iters;it++){
    memcpy(trial,cur,sizeof trial); int ta=pa,tb=pb;
    int k=1+rand()%3;
    for(int r=0;r<k;r++){ int i=rand()%A,j=rand()%Bb; ll d=(rand()%2? 1:-1)*(1+rand()%((rand()%4==0)?(Mmax/4+1):5));
      trial[i][j]+=d; if(trial[i][j]<0) trial[i][j]=0; }
    if(rand()%10==0){ ta=rand()%6; tb=rand()%4; if(ta==0&&tb==0) ta=1; }
    if(trial[ta][tb]<1) trial[ta][tb]=1;
    if(mass(trial)>Mmax) continue;
    int s=sim(trial,ta,tb);
    if(s>=best || rand()%2000==0){ memcpy(cur,trial,sizeof cur); pa=ta; pb=tb;
      if(s>best){best=s; memcpy(bestst,trial,sizeof bestst); bpa=ta; bpb=tb;} }
  }
  printf("Mmax=%lld best survival %d start (%d,%d) state:",Mmax,best,bpa,bpb);
  for(int i=0;i<G;i++)for(int j=0;j<G;j++) if(bestst[i][j]) printf(" %d,%d:%lld",i,j,bestst[i][j]);
  printf("\n"); return 0;
}
