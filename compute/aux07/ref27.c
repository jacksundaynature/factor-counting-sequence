// Referee checks for notes/04 §27 on the real prefix of A124056.
// usage: ref27 Ffile N T K
//  (1) F(n) <= n+1, pair injectivity of (F(n),F(n+1)) for n <= N
//  (2) counter-window identity |J_v| = h(v)+P(v), J_v = (c_T(v), c_N(v)] subset [1, N+1]
//  (3) core inequality  #(J_v ∩ Phi_K) <= P(v) + x(v)  (exact, no +1 slack except visit at N)
//      Phi_K = {m : Omega(m) < K};  x(v) = #{t in (T,N] : F(t)=v, Omega(F(t+1)) < K}
//  (4) Theorem E quantities at eps=0.15: #{n<=N : F(n) <= N^0.85}, max_{d<N^0.7} occ_N(d)
//  (5) F(n+1) = 2 + sum_{d|F(n), d>1} occ_n(d)  spot check
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef long long ll;
int main(int argc,char**argv){
  const char*fn=argv[1]; ll N=atoll(argv[2]), T=atoll(argv[3]); int K=atoi(argv[4]);
  FILE*f=fopen(fn,"rb"); if(!f){perror("open");return 1;}
  uint32_t*F=malloc(sizeof(uint32_t)*(N+2)); size_t got=fread(F,4,N+2,f); fclose(f);
  if((ll)got<N+2){fprintf(stderr,"file too short %zu\n",got);return 1;}
  ll W=N+2;
  uint8_t*Om=calloc(W+1,1); uint32_t*spf=calloc(W+1,4);
  for(ll i=2;i<=W;i++) if(!spf[i]) for(ll j=i;j<=W;j+=i) if(!spf[j]) spf[j]=i;
  for(ll x=2;x<=W;x++) Om[x]=Om[x/spf[x]]+1;
  // (1)
  ll bad1=0; for(ll n=0;n<=N;n++) if(F[n]>n+1) bad1++;
  // pair injectivity: for each value v the successors at its occurrences must strictly increase
  uint32_t*lastsucc=calloc(W+1,4); ll bad1b=0;
  for(ll n=0;n<=N;n++){ uint32_t v=F[n],s=F[n+1]; if(lastsucc[v] && s<=lastsucc[v]) bad1b++; lastsucc[v]=s; }
  // occurrences
  uint32_t*occT=calloc(W+1,4),*occN=calloc(W+1,4);
  for(ll n=0;n<=N;n++){ occN[F[n]]++; if(n<=T) occT[F[n]]++; }
  ll*cT=calloc(W+1,8),*cN=calloc(W+1,8),*Pv=calloc(W+1,8);
  for(ll d=1;d<=W;d++) if(occN[d]) for(ll m=d;m<=W;m+=d){ cT[m]+=occT[d]; cN[m]+=occN[d]; if(m>d&&d>1) Pv[m]+=occN[d]-occT[d]; }
  ll*xv=calloc(W+1,8); ll X=0;
  for(ll t=T+1;t<=N;t++) if(Om[F[t+1]]<K){ xv[F[t]]++; if(t+1<=N) X++; }
  ll*cs=calloc(W+2,8); for(ll m=1;m<=W;m++) cs[m]=cs[m-1]+(Om[m]<K);
  ll tested=0,bad2=0,bad3=0,outside=0; double worst=-1e18;
  for(ll v=2;v<=W;v++){ ll h=(ll)occN[v]-occT[v]; if(h<=0) continue; tested++;
    if(cN[v]-cT[v]!=h+Pv[v]) bad2++;
    if(cN[v]>N+1||cT[v]<0) outside++;
    ll lhs=cs[cN[v]]-cs[cT[v]]; ll rhs=Pv[v]+xv[v];
    if(lhs>rhs) bad3++; if(lhs-rhs>worst) worst=lhs-rhs; }
  // (4)
  double a=pow((double)N,0.85), b=pow((double)N,0.7);
  ll cntI=0; for(ll n=0;n<=N;n++) if(F[n]<=a) cntI++;
  ll mx=0,arg=0; for(ll d=1;d<b&&d<=W;d++) if(occN[d]>mx){mx=occN[d];arg=d;}
  // (5) spot check of the successor formula at random n
  ll bad5=0; srand(1);
  for(int r=0;r<200;r++){ ll n=1+rand()%(N-1); ll s=0; uint32_t x=F[n];
    for(ll j=0;j<=n;j++) if(x%F[j]==0) s++; if(s!=F[n+1]) bad5++; }
  printf("N=%lld T=%lld K=%d | F<=n+1 viol %lld, pair-inj viol %lld | values %lld: |J|=h+P viol %lld, J outside [0,N+1] %lld, core viol %lld (max lhs-rhs %.0f) | X=%lld of %lld\n",
    N,T,K,bad1,bad1b,tested,bad2,outside,bad3,worst,X,N-T);
  printf("  E(eps=.15): #{F(n)<=N^.85}=%lld (N/4=%lld)  max occ_N(d), d<N^.7: %lld at d=%lld (N^.84=%.0f)  succ-formula viol %lld/200\n",
    cntI,N/4,mx,arg,pow((double)N,0.84),bad5);
  return 0;
}
