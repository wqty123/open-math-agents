#include <bits/stdc++.h>
#include <omp.h>
using namespace std;using u64=unsigned long long;
struct Graph{int n=0;u64 a[9]={};};
static inline void add(Graph&g,int u,int v){g.a[u]|=1ull<<v;g.a[v]|=1ull<<u;}
static inline void rem(Graph&g,int u,int v){g.a[u]&=~(1ull<<v);g.a[v]&=~(1ull<<u);}
static inline bool adj(const Graph&g,int u,int v){return g.a[u]>>v&1;}
static int deg(const Graph&g,int u){return __builtin_popcountll(g.a[u]);}
static u64 inv(const Graph&g){
 vector<int>d(g.n);for(int i=0;i<g.n;i++)d[i]=deg(const_cast<Graph&>(g),i);
 u64 h=1469598103934665603ull;auto mix=[&](u64 x){h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);};
 mix(g.n);auto dd=d;sort(dd.begin(),dd.end());for(int x:dd)mix(x);
 vector<array<int,6>> sig(g.n);for(auto &x:sig)x.fill(0);
 for(int i=0;i<g.n;i++){int z=0;sig[i][z++]=d[i];vector<int> nb;for(int j=0;j<g.n;j++)if(adj(const_cast<Graph&>(g),i,j))nb.push_back(d[j]);sort(nb.begin(),nb.end());for(int x:nb)sig[i][z++]=x;}
 sort(sig.begin(),sig.end());for(auto x:sig)for(int y:x)mix(y);return h;
}
static bool isoRec(const Graph&A,const Graph&B,int mp[9],u64 used,int depth){
 int n=A.n;if(depth==n)return true;int bx=-1;u64 bcand=0;int bc=99;
 for(int x=0;x<n;x++)if(mp[x]<0){u64 cand=0;for(int y=0;y<n;y++)if(!(used>>y&1)&&deg(const_cast<Graph&>(A),x)==deg(const_cast<Graph&>(B),y)){bool ok=true;for(int z=0;z<n&&ok;z++)if(mp[z]>=0&&adj(const_cast<Graph&>(A),x,z)!=adj(const_cast<Graph&>(B),y,mp[z]))ok=false;if(ok)cand|=1ull<<y;}int c=__builtin_popcountll(cand);if(c<bc){bc=c;bx=x;bcand=cand;}}
 if(!bc)return false;int x=bx;for(int y=0;y<n;y++)if(bcand>>y&1){mp[x]=y;if(isoRec(A,B,mp,used|(1ull<<y),depth+1))return true;mp[x]=-1;}return false;
}
static bool iso(const Graph&A,const Graph&B){if(A.n!=B.n)return false;int mp[9];for(int i=0;i<9;i++)mp[i]=-1;return isoRec(A,B,mp,0,0);}
struct Index{unordered_map<u64,vector<int>> bucket;vector<Graph> reps;bool add(const Graph&g){u64 z=inv(g);auto &v=bucket[z];for(int ix:v)if(iso(reps[ix],g))return false;v.push_back(reps.size());reps.push_back(g);return true;}};
int main(){
 vector<Index> layer(10);
 for(int c:{3,5,7,9}){Graph g;g.n=c;for(int i=0;i<c;i++)add(g,i,(i+1)%c);layer[c].add(g);}
 for(int n=3;n<9;n++){
  for(const Graph&g:layer[n].reps){
   // open odd ears length3+
   for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
    if(deg(const_cast<Graph&>(g),a)>=4||deg(const_cast<Graph&>(g),b)>=4)continue;
    for(int L=3;L<=7;L+=2){int av=L-1;if(n+av>9)continue;Graph q=g;q.n=n+av;int prev=a;for(int z=0;z<av;z++){int x=n+z;add(q,prev,x);prev=x;}add(q,prev,b);layer[n+av].add(q);}
   }
   // closed odd ears length3+
   for(int a=0;a<n;a++){
    if(deg(const_cast<Graph&>(g),a)>2)continue;
    for(int L=3;L<=7;L+=2){int av=L-1;if(n+av>9)continue;Graph q=g;q.n=n+av;int prev=a;for(int z=0;z<av;z++){int x=n+z;add(q,prev,x);prev=x;}add(q,prev,a);layer[n+av].add(q);}
   }
  }
  cerr<<"n"<<n<<" states"<<layer[n].reps.size()<<"\n";
 }
 for(int n=3;n<=9;n++)cerr<<"skeleton n"<<n<<" count "<<layer[n].reps.size()<<"\n";
 Index finals;long long additions=0;int ns=layer[9].reps.size();vector<Index> locals(omp_get_max_threads());vector<long long> ladd(omp_get_max_threads());
 #pragma omp parallel for schedule(dynamic,4)
 for(int si=0;si<ns;si++){
  int tid=omp_get_thread_num();const Graph&sk=layer[9].reps[si];vector<pair<int,int>> miss;
  for(int i=0;i<9;i++)for(int j=i+1;j<9;j++)if(!adj(const_cast<Graph&>(sk),i,j))miss.push_back({i,j});
  function<void(int,Graph&)> rec=[&](int pos,Graph&g){
   if(pos==(int)miss.size()){locals[tid].add(g);return;}
   rec(pos+1,g);auto [u,v]=miss[pos];
   if(deg(const_cast<Graph&>(g),u)<4&&deg(const_cast<Graph&>(g),v)<4){add(g,u,v);ladd[tid]++;rec(pos+1,g);rem(g,u,v);}
  };
  Graph cp=sk;rec(0,cp);
 }
 long long lt=0;for(auto &x:locals){lt+=x.reps.size();for(auto&g:x.reps)finals.add(g);}for(long long x:ladd)additions+=x;
 cerr<<"local "<<lt<<" final "<<finals.reps.size()<<" additions "<<additions<<"\n";
 ofstream out("/tmp/fc9.hex");for(auto&g:finals.reps){for(int i=0;i<9;i++)out<<hex<<g.a[i]<<" ";out<<"\n";}
}
