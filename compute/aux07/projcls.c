// Referee checks for notes/05 §10 (Theorem 10.1/10.2, class form of the §27 chain) in proj_S worlds.
// a(0)=1, a(n+1) = #{j<=n : g(a(j)) | g(a(n))},  g = S-part (product of prime powers p^e || m with p in S).
// usage: projcls MODE N T K
//   MODE 1: S = odd primes (E={2});  2: S = primes = 1 mod 4;  3: S = primes = 3 mod 4;  4: S = primes > 3
//   5: S = {2,3} (finite S, for comparison)
// Checks: a(n)<=n+1; pair injectivity; class-form L6 for every class v>1 visited in (T,N]:
//   |J_v| = h(v)+P(v) (P includes class-1 visits), #(J_v ∩ Phi) <= P(v)+x(v), Phi={m: Omega(g(m))<K};
//   Theorem E (class form) quantities; class-1 counts; h(1) <= X (class-1 terms are exceptional).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef long long ll;
static int MODE;
static int inS(ll p){
  switch(MODE){case 1: return p!=2; case 2: return p%4==1; case 3: return p%4==3; case 4: return p>3;
    case 5: return p==2||p==3;} return 0; }
int main(int argc,char**argv){
  MODE=atoi(argv[1]); ll N=atoll(argv[2]), T=atoll(argv[3]); int K=atoi(argv[4]);
  ll W=N+3;
  uint32_t*spf=calloc(W+1,4);
  for(ll i=2;i<=W;i++) if(!spf[i]) for(ll j=i;j<=W;j+=i) if(!spf[j]) spf[j]=i;
  uint32_t*g=malloc(4*(W+1)); uint8_t*Omg=calloc(W+1,1);
  g[1]=1; for(ll x=2;x<=W;x++){ ll p=spf[x]; g[x]=g[x/p]*(inS(p)?p:1); Omg[x]=Omg[x/p]+(inS(p)?1:0); }
  uint32_t*a=malloc(4*(N+2)); uint32_t*co=calloc(W+1,4), *coT=calloc(W+1,4);
  // divisor enumeration of g(a(n)) (S-number): factor via spf
  a[0]=1; co[g[1]]++; if(0<=T) coT[g[1]]++;
  ll divs[4096];
  for(ll n=0;n<=N;n++){
    ll s=g[a[n]]; int nd=1; divs[0]=1; ll x=s;
    while(x>1){ ll p=spf[x]; int e=0; while(x%p==0){x/=p;e++;} int cur=nd; ll pk=1;
      for(int k=1;k<=e;k++){ pk*=p; for(int i=0;i<cur;i++) divs[nd++]=divs[i]*pk; } }
    ll c=0; for(int i=0;i<nd;i++) c+=co[divs[i]];
    a[n+1]=(uint32_t)c;
    if(n+1<=N){ co[g[c]]++; if(n+1<=T) coT[g[c]]++; }
  }
  ll bad1=0,badpair=0; uint32_t*last=calloc(W+1,4);
  for(ll n=0;n<=N;n++){ if(a[n]>n+1) bad1++; uint32_t v=a[n],s=a[n+1]; if(last[v]&&s<=last[v]) badpair++; last[v]=s; }
  // window counters per class v: c_T(v), c_N(v) = sum over class divisors d|v of co
  ll*cT=calloc(W+1,8),*cN=calloc(W+1,8),*Pv=calloc(W+1,8);
  for(ll d=1;d<=W;d++) if(co[d]) for(ll m=d;m<=W;m+=d) if(g[m]==m){ cT[m]+=coT[d]; cN[m]+=co[d]; if(m>d) Pv[m]+=co[d]-coT[d]; }
  ll*xv=calloc(W+1,8); ll X=0, h1=0;
  for(ll t=T+1;t<=N;t++){ if(Omg[a[t+1]]<K) { xv[g[a[t]]]++; if(t+1<=N) X++; } if(g[a[t]]==1) h1++; }
  ll*cs=calloc(W+2,8); for(ll m=1;m<=W;m++) cs[m]=cs[m-1]+(Omg[m]<K);
  ll tested=0,badlen=0,badcore=0,outside=0;
  for(ll v=2;v<=W;v++){ if(g[v]!=v) continue; ll h=(ll)co[v]-coT[v]; if(h<=0) continue; tested++;
    if(cN[v]-cT[v]!=h+Pv[v]) badlen++;
    if(cN[v]>N+1){outside++; continue;}
    ll lhs=cs[cN[v]]-cs[cT[v]]; if(lhs>Pv[v]+xv[v]) badcore++; }
  double A85=pow(N,0.85),A7=pow(N,0.7); ll cntI=0; for(ll n=0;n<=N;n++) if(a[n]<=A85) cntI++;
  ll mx=0,arg=0; for(ll d=1;d<A7&&d<=W;d++) if(g[d]==d&&co[d]>mx){mx=co[d];arg=d;}
  printf("MODE %d N=%lld T=%lld K=%d | a<=n+1 viol %lld pair viol %lld | classes %lld: |J|=h+P viol %lld, core viol %lld, J beyond N+1 %lld | X=%lld h(1)=%lld (h1<=X+1: %s) | class-1 total co(1)=%u\n",
    MODE,N,T,K,bad1,badpair,tested,badlen,badcore,outside,X,h1,(h1<=X+1)?"yes":"NO",co[1]);
  printf("   E: #{a(n)<=N^.85}=%lld (N/4=%lld)  max co_N(d), d<N^.7: %lld at d=%lld (N^.84=%.0f)\n",cntI,N/4,mx,arg,pow(N,0.84));
  return 0;
}
