#include <bits/stdc++.h>
#define set nauty_set
#include <nauty/nauty.h>
#undef MAXN
using namespace std;
const int N=11;
// canonical adjacency as 55-bit mask in column order (j outer, i inner)
static inline uint64_t canonG(uint64_t bits){
 int n=N,m=SETWORDSNEEDED(n);static thread_local setword g[16],cg[16];int lab[16],ptn[16],orbits[16];
 EMPTYGRAPH(g,m,n);
 int z=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,z++)if(bits>>z&1)ADDONEEDGE(g,i,j,m);
 for(int i=0;i<n;i++){lab[i]=i;ptn[i]=1;}ptn[n-1]=0;
 DEFAULTOPTIONS_GRAPH(options);options.getcanon=TRUE;statsblk stats;
 densenauty(g,lab,ptn,orbits,&options,&stats,m,n,cg);
 uint64_t out=0;z=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,z++)if(ISELEMENT(cg+i*m,j))out|=1ULL<<z;
 return out;
}
static inline void adjmask(uint64_t bits,int adj[N]){
 for(int i=0;i<N;i++)adj[i]=0;
 int z=0;for(int j=1;j<N;j++)for(int i=0;i<j;i++,z++)if(bits>>z&1){adj[i]|=1<<j;adj[j]|=1<<i;}
}
static inline bool connectedAdj(int adj[N]){
 int support=0;
 for(int v=0;v<N;v++)if(adj[v])support|=1<<v;
 if(!support)return true;
 int first=__builtin_ctz(support),seen=1<<first;
 for(;;){
  int add=0;
  for(int v=0;v<N;v++)if(seen>>v&1)add|=adj[v];
  int ns=seen|add;
  if(ns==seen)break;
  seen=ns;
 }
 return (seen&support)==support;
}
int main(){
 ofstream out("/tmp/tf_states.txt");
 unordered_set<uint64_t> cur,nxt;cur.insert(0);
 for(int e=0;e<=27;e++){
  long long full=0,min2=0;
  for(uint64_t key:cur){int adj[N];adjmask(key,adj);int deg0=0,mn=99;for(int v=0;v<N;v++){int dg=__builtin_popcount(adj[v]);mn=min(mn,dg);if(!dg)deg0++;}if(!deg0)full++;if(mn>=2)min2++;}
  cerr<<"e"<<e<<" states "<<cur.size()<<" full "<<full<<" min2 "<<min2<<"\n";
  vector<uint64_t> vv(cur.begin(),cur.end());sort(vv.begin(),vv.end());for(uint64_t x:vv)out<<e<<" "<<hex<<x<<dec<<"\n";
  if(e==27)break;
  nxt.clear();long long attempts=0,childsuccess=0;
  for(uint64_t key:cur){
   int adj[N];adjmask(key,adj);
   for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)if(!(adj[a]>>b&1)){
    attempts++;
    if(__builtin_popcount(adj[a])>=5||__builtin_popcount(adj[b])>=5)continue;
    if(adj[a]&adj[b])continue; // triangle
    // forward min-degree feasibility: vertex must still be able to reach degree2 by final edge count
    bool bad=false;
    int rem=27-(e+1);
    for(int v=0;v<N;v++){
     int deg=__builtin_popcount(adj[v])+(v==a||v==b);
     int avail=0;for(int u=0;u<N;u++)if(u!=v&&!(adj[v]>>u&1)&&!(u==a&&v==b)&&!(u==b&&v==a))avail++;
     if(deg+min(rem,avail)<2){bad=true;break;}
    }
    if(bad)continue;
    uint64_t child=key;
    int idx=(b*(b-1))/2+a;child|=1ULL<<idx;
    int cadj[N];memcpy(cadj,adj,sizeof(cadj));cadj[a]|=1<<b;cadj[b]|=1<<a;
    if(!connectedAdj(cadj))continue;
    childsuccess++;
    nxt.insert(canonG(child));
   }
  }
  cerr<<"  attempts "<<attempts<<" connchild "<<childsuccess<<" next "<<nxt.size()<<"\n";
  cur.swap(nxt);
 }
}
