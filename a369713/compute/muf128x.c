// Independent C version (notes/05). Factorization poset of n with exponent shape e (argv), Moebius mu(x,top).
// Factor = nonzero exponent vector, encoded mixed-radix as int code in [1, prod(e_i+1)). Element = non-increasing code list.
// Up-sets by bitsets in order of increasing #parts; mu(x) = -sum_{y in up(x), y!=x} mu(y).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef __int128 i128;
int T, E[16], R[16], NC; // radix
int TOT; // Omega
int *elems; int *elen; int NE=0, CAP=0; int MAXP;
int **parts;
static void dec(int c,int*v){for(int i=0;i<T;i++){v[i]=c%R[i];c/=R[i];}}
static int enc(int*v){int c=0;for(int i=T-1;i>=0;i--)c=c*R[i]+v[i];return c;}
// hash table of elements
#define HB 24
uint64_t HS; int *htab;
static uint64_t hsh(int*p,int l){uint64_t h=1469598103934665603ULL;for(int i=0;i<l;i++){h^=p[i]+1;h*=1099511628211ULL;}h^=l;return h;}
static int find(int*p,int l){uint64_t h=hsh(p,l)&(HS-1);while(htab[h]>=0){int j=htab[h];if(elen[j]==l&&!memcmp(parts[j],p,l*sizeof(int)))return j;h=(h+1)&(HS-1);}return -1-(int)h;}
static void addel(int*p,int l){int r=find(p,l);if(r>=0)return;int h=-1-r;if(NE==CAP){CAP=CAP?CAP*2:1024;parts=realloc(parts,CAP*sizeof(int*));elen=realloc(elen,CAP*sizeof(int));}
 parts[NE]=malloc(l*sizeof(int));memcpy(parts[NE],p,l*sizeof(int));elen[NE]=l;htab[h]=NE;NE++;}
int cur[256]; int rem[16];
static void gen(int maxc,int l){ int z=1;for(int i=0;i<T;i++)if(rem[i])z=0; if(z){addel(cur,l);return;}
 for(int c=maxc;c>=1;c--){int v[16];dec(c,v);int ok=1;for(int i=0;i<T;i++)if(v[i]>rem[i]){ok=0;break;} if(!ok)continue;
  for(int i=0;i<T;i++)rem[i]-=v[i]; cur[l]=c; gen(c,l+1); for(int i=0;i<T;i++)rem[i]+=v[i];}}
static int cmpd(const void*a,const void*b){return *(int*)b-*(int*)a;}
static void p128(i128 v){char b[64];int i=63;b[i]=0;int neg=v<0;if(neg)v=-v;if(v==0){printf("0");return;}while(v){b[--i]='0'+(int)(v%10);v/=10;}if(neg)printf("-");printf("%s",&b[i]);}
int main(int argc,char**argv){T=argc-1;NC=1;TOT=0;for(int i=0;i<T;i++){E[i]=atoi(argv[i+1]);R[i]=E[i]+1;NC*=R[i];TOT+=E[i];}
 HS=1ULL<<HB; htab=malloc(HS*sizeof(int)); memset(htab,-1,HS*sizeof(int));
 for(int i=0;i<T;i++)rem[i]=E[i]; gen(NC-1,0);
 // sort indices by length
 int *ord=malloc(NE*sizeof(int)); int k=0; for(int l=1;l<=TOT;l++)for(int j=0;j<NE;j++)if(elen[j]==l)ord[k++]=j;
 int *pos=malloc(NE*sizeof(int)); for(int i=0;i<NE;i++)pos[ord[i]]=i; // new index = position
 int W=(NE+63)/64; uint64_t *up=calloc((size_t)NE*W,8); i128 *mu=calloc(NE,16);
 fprintf(stderr,"#P %d, bitset %.1f MB\n",NE,(double)NE*W*8/1e6);
 int tmp[256];
 for(int ii=0;ii<NE;ii++){int j=ord[ii]; int l=elen[j]; int*p=parts[j]; uint64_t*U=up+(size_t)ii*W; U[ii>>6]|=1ULL<<(ii&63);
  for(int a=0;a<l;a++)for(int b=a+1;b<l;b++){int va[16],vb[16];dec(p[a],va);dec(p[b],vb);for(int t=0;t<T;t++)va[t]+=vb[t];int c=enc(va);
    int m=0;for(int q=0;q<l;q++)if(q!=a&&q!=b)tmp[m++]=p[q];tmp[m++]=c;qsort(tmp,m,sizeof(int),cmpd);int g=find(tmp,m);if(g<0){fprintf(stderr,"bug\n");return 1;}
    uint64_t*V=up+(size_t)pos[g]*W; int lim=(pos[g]>>6)+1; for(int w=0;w<lim;w++)U[w]|=V[w];}
  if(l==1)mu[ii]=1; else {i128 s=0; for(int w=0;w<=(ii>>6);w++){uint64_t x=U[w]; if(w==(ii>>6)) x&=~(1ULL<<(ii&63)); while(x){int bt=__builtin_ctzll(x);s+=mu[w*64+bt];x&=x-1;}} mu[ii]=-s;}
 }
 // stats
 i128 S=0,signed_=0; int viol=0,Lv=0; double mr=0; long double H=0; i128 mub=0;
 for(int ii=0;ii<NE;ii++){int j=ord[ii];int l=elen[j];int*p=parts[j]; i128 m=mu[ii]; S+= m<0?-m:m; i128 sg=(l%2==1)?m:-m; signed_+=sg; if(sg<0)viol++;
  long double o=1; {int q=1; for(int a=0;a<l;a++){o*=(a+1); if(a>0&&p[a]==p[a-1]){q++;o/=q;} else q=1;}} H+=o;
  long double r=(long double)(m<0?-m:m)/o; if(l>1&&r>mr)mr=r; if((long double)(m<0?-m:m)>o)Lv++; if(l==TOT)mub=m;}
 printf("EXACT S ");p128(S);printf(" signed ");p128(signed_);printf("\n");printf("shape");for(int i=0;i<T;i++)printf(" %d",E[i]);printf(" #P %d S %.6Le signed %.6Le H %.6Le S/H %.4Lf H1viol %d Lviol %d maxratio %.3f mu(bottom) %.0Lf\n",NE,(long double)S,(long double)signed_,H,(long double)S/H,viol,Lv,mr,(long double)mub);
 return 0;}
