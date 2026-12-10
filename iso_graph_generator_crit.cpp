#include <bits/stdc++.h>
using namespace std;
#ifndef NN
#define NN 9
#endif
#ifndef DD
#define DD 4
#endif
#ifndef RR
#define RR 5
#endif
const int N=NN,D=DD,EMAX=(NN*DD)/2;
static inline void adjmask(uint64_t bits,int adj[N]){for(int i=0;i<N;i++)adj[i]=0;int z=0;for(int j=1;j<N;j++)for(int i=0;i<j;i++,z++)if(bits>>z&1){adj[i]|=1<<j;adj[j]|=1<<i;}}
static inline bool connectedAdj(int adj[N]){int support=0;for(int v=0;v<N;v++)if(adj[v])support|=1<<v;if(!support)return true;int first=__builtin_ctz(support),seen=1<<first;for(;;){int add=0;for(int v=0;v<N;v++)if(seen>>v&1)add|=adj[v];int ns=seen|add;if(ns==seen)break;seen=ns;}return (seen&support)==support;}
static inline uint64_t mix(uint64_t h,uint64_t x){h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;}
static inline uint64_t invariant(uint64_t bits){int adj[N];adjmask(bits,adj);int ds[N];for(int i=0;i<N;i++)ds[i]=__builtin_popcount(adj[i]);sort(ds,ds+N);uint64_t h=0x123456789abcdef0ULL;for(int x:ds)h=mix(h,x);vector<array<int,10>> vv;for(int v=0;v<N;v++){array<int,10> t{};int z=0;t[0]=__builtin_popcount(adj[v]);for(int u=0;u<N;u++)if(adj[v]>>u&1)t[++z]=__builtin_popcount(adj[u]);sort(t.begin()+1,t.begin()+1+z);vv.push_back(t);}sort(vv.begin(),vv.end());for(auto&t:vv)for(int x:t)h=mix(h,x);long long c4=0;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){int c=__builtin_popcount(adj[a]&adj[b]);c4+=1LL*c*(c-1)/2;}c4/=2;return mix(h,c4);}
struct Iso{int a[N],b[N],mapab[N],usedb;bool rec(int left){if(!left)return true;int best=-1,bn=99;for(int v=0;v<N;v++)if(mapab[v]<0){int cand=0,dv=__builtin_popcount(a[v]);for(int u=0;u<N;u++)if(!(usedb>>u&1)&&__builtin_popcount(b[u])==dv)cand++;if(cand<bn){bn=cand;best=v;if(cand<=1)break;}}int v=best;for(int u=0;u<N;u++)if(!(usedb>>u&1)&&__builtin_popcount(b[u])==__builtin_popcount(a[v])){bool ok=1;for(int x=0;x<N&&ok;x++)if(mapab[x]>=0){bool e1=(a[v]>>x)&1,e2=(b[u]>>mapab[x])&1;if(e1!=e2)ok=0;}if(ok){mapab[v]=u;usedb|=1<<u;if(rec(left-1))return true;usedb&=~(1<<u);mapab[v]=-1;}}return false;}bool run(int aa[N],int bb[N]){memcpy(a,aa,sizeof(a));memcpy(b,bb,sizeof(b));for(int i=0;i<N;i++)mapab[i]=-1;usedb=0;return rec(N);}};

static bool colorableMask(int adj[N],int mask,int K){
 int col[N];for(int i=0;i<N;i++)col[i]=-1;
 int vs[N],zn=0;for(int i=0;i<N;i++)if(mask>>i&1)vs[zn++]=i;
 function<bool(int)> bt=[&](int z)->bool{
  if(z==zn)return true;
  int best=z,bf=-1,bd=-1;
  for(int ii=z;ii<zn;ii++){
   int v=vs[ii],f=0;for(int jj=0;jj<z;jj++){int u=vs[jj];if((adj[v]>>u&1)&&col[u]>=0)f|=1<<col[u];}
   int pc=__builtin_popcount((unsigned)f),dg=__builtin_popcount((unsigned)adj[v]);
   if(pc>bf||(pc==bf&&dg>bd)){bf=pc;bd=dg;best=ii;}
  }
  swap(vs[z],vs[best]);int v=vs[z],f=0;
  for(int jj=0;jj<z;jj++){int u=vs[jj];if((adj[v]>>u&1)&&col[u]>=0)f|=1<<col[u];}
  for(int c=0;c<K;c++)if(!(f>>c&1)){col[v]=c;if(bt(z+1))return true;col[v]=-1;}
  return false;
 };
 return bt(0);
}
static bool exactcritcomp(uint64_t bits,int r){
 int h[N];adjmask(bits,h);int g[N]={};int full=(1<<N)-1;
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j&&!(h[i]>>j&1))g[i]|=1<<j;
 if(colorableMask(g,full,r-1))return false;
 for(int x=0;x<N;x++)if(!colorableMask(g,full&~(1<<x),r-1))return false;
 return true;
}

int main(){vector<uint64_t>cur{0};long long scans=0,isotests=0,attempts=0,viable=0,fulltotal=0,crittotal=0;for(int e=0;e<=EMAX;e++){long long full=0,crit=0;for(auto x:cur){int a[N];adjmask(x,a);bool f=1;for(int i=0;i<N;i++)if(!a[i])f=0;if(f){full++; if(exactcritcomp(x,RR))crit++;}}fulltotal+=full;crittotal+=crit;cerr<<"e"<<e<<" states "<<cur.size()<<" full "<<full<<" crit "<<crit<<"\n";if(e==EMAX)break;vector<uint64_t>nxt;unordered_map<uint64_t,vector<int>>buckets;auto findiso=[&](uint64_t child,int cadj[N])->bool{uint64_t h=invariant(child);auto&v=buckets[h];scans+=v.size();for(int ix:v){int badj[N];adjmask(nxt[ix],badj);Iso iso;isotests++;if(iso.run(cadj,badj))return true;}return false;};for(uint64_t key:cur){int adj[N];adjmask(key,adj);for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)if(!(adj[a]>>b&1)){attempts++;if(__builtin_popcount(adj[a])>=D||__builtin_popcount(adj[b])>=D)continue;int cadj[N];memcpy(cadj,adj,sizeof(cadj));cadj[a]|=1<<b;cadj[b]|=1<<a;if(!connectedAdj(cadj))continue;viable++;int idx=(b*(b-1))/2+a;uint64_t child=key|(1ULL<<idx);if(!findiso(child,cadj)){nxt.push_back(child);buckets[invariant(child)].push_back((int)nxt.size()-1);}}}cur.swap(nxt);}cerr<<"TOTAL attempts "<<attempts<<" viable "<<viable<<" scans "<<scans<<" isotests "<<isotests<<" fulltotal "<<fulltotal<<" crittotal "<<crittotal<<"\n";}
