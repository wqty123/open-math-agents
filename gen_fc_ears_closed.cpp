#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using u64=unsigned long long;
struct Graph{int n=0;unsigned long long a[11]={};};
static inline void add(Graph&g,int u,int v){g.a[u]|=1ull<<v;g.a[v]|=1ull<<u;}
static inline void rem(Graph&g,int u,int v){g.a[u]&=~(1ull<<v);g.a[v]&=~(1ull<<u);}
static inline bool adj(const Graph&g,int u,int v){return g.a[u]>>v&1;}
static int deg(const Graph&g,int u){return __builtin_popcountll(g.a[u]);}
static bool trianglefree(const Graph&g){
 for(int i=0;i<g.n;i++)for(int j=i+1;j<g.n;j++)if(adj(const_cast<Graph&>(g),i,j)) if((g.a[i]&g.a[j]))return false;
 return true;
}
static u64 inv(const Graph&g){
 vector<int>d(g.n),tr(g.n);
 for(int i=0;i<g.n;i++){d[i]=deg(const_cast<Graph&>(g),i);tr[i]=__builtin_popcountll(g.a[i]&0);}
 u64 h=1469598103934665603ull;
 auto mix=[&](u64 x){h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);};
 mix(g.n);vector<int> dd=d;sort(dd.begin(),dd.end());for(int x:dd)mix(x);
 // one-round degree-neighborhood multisets
 vector<array<int,8>> sig(g.n);for(auto &x:sig)x.fill(0);
 for(int i=0;i<g.n;i++){int z=0;sig[i][z++]=d[i];vector<int> nb;for(int j=0;j<g.n;j++)if(adj(const_cast<Graph&>(g),i,j))nb.push_back(d[j]);sort(nb.begin(),nb.end());for(int x:nb)sig[i][z++]=x;}
 sort(sig.begin(),sig.end());for(auto x:sig)for(int y:x)mix(y);
 return h;
}
static bool isoRec(const Graph&A,const Graph&B,int mp[11],u64 used,int depth){
 int n=A.n;if(depth==n)return true;
 // choose unmapped source minimum candidates
 int bx=-1;u64 bcand=0;int bc=99;
 for(int x=0;x<n;x++)if(mp[x]<0){
  u64 cand=0;
  for(int y=0;y<n;y++)if(!(used>>y&1)&&deg(const_cast<Graph&>(A),x)==deg(const_cast<Graph&>(B),y)){
   bool ok=true;
   for(int z=0;z<n&&ok;z++)if(mp[z]>=0){
    bool az=adj(const_cast<Graph&>(A),x,z),by=adj(const_cast<Graph&>(B),y,mp[z]);
    if(az!=by)ok=false;
   }
   if(ok)cand|=1ull<<y;
  }
  int c=__builtin_popcountll(cand);if(c<bc){bc=c;bx=x;bcand=cand;}
 }
 if(bc==0)return false;
 int x=bx;
 for(int y=0;y<A.n;y++)if(bcand>>y&1){mp[x]=y;if(isoRec(A,B,mp,used|(1ull<<y),depth+1))return true;mp[x]=-1;}
 return false;
}
static bool iso(const Graph&A,const Graph&B){if(A.n!=B.n)return false;int mp[11];for(int i=0;i<11;i++)mp[i]=-1;return isoRec(A,B,mp,0,0);}
struct Index{
 unordered_map<u64,vector<int>> bucket;vector<Graph> reps;
 bool find(const Graph&g){auto it=bucket.find(inv(g));if(it==bucket.end())return false;for(int ix:it->second)if(iso(reps[ix],g))return true;return false;}
 bool add(const Graph&g){u64 z=inv(g);auto &v=bucket[z];for(int ix:v)if(iso(reps[ix],g))return false;v.push_back(reps.size());reps.push_back(g);return true;}
};
int main(){
 vector<Index> layer(12);
 // initial cycles length5,7,9,11 trianglefree (3 excluded)
 for(int c: {5,7,9,11}){Graph g;g.n=c;for(int i=0;i<c;i++)add(g,i,(i+1)%c);layer[c].add(g);}
 for(int n=5;n<11;n++){
  auto &cur=layer[n];long long attempts=0;
  for(const Graph&g:cur.reps){
   for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
    if(deg(const_cast<Graph&>(g),a)>=5||deg(const_cast<Graph&>(g),b)>=5)continue;
    for(int L=3;L<=9;L+=2){
     int addv=L-1;if(n+addv>11)continue;
     Graph q=g;q.n=n+addv;
     int prev=a;
     for(int z=0;z<addv;z++){int x=n+z;add(q,prev,x);prev=x;}
     add(q,prev,b);attempts++;
     layer[n+addv].add(q);
    }
   }
   // closed odd ears: odd cycle attached at one existing vertex, needed for cutvertex cases
   for(int a=0;a<n;a++){
    if(deg(const_cast<Graph&>(g),a)>3)continue;
    for(int L=5;L<=9;L+=2){
     int addv=L-1;if(n+addv>11)continue;
     Graph q=g;q.n=n+addv;
     int prev=a;
     for(int z=0;z<addv;z++){int x=n+z;add(q,prev,x);prev=x;}
     add(q,prev,a);attempts++;
     layer[n+addv].add(q);
    }
   }
  }
  cerr<<"n"<<n<<" states"<<cur.reps.size()<<" attempts"<<attempts<<"\n";
 }
 for(int n=5;n<=11;n++)cerr<<"skeleton n"<<n<<" count "<<layer[n].reps.size()<<"\n";
 // chord closure at n11, parallel per skeleton with local dedup then exact merge
 Index finals;long long additions=0;
 int ns=layer[11].reps.size();
 vector<Index> locals(omp_get_max_threads());
 vector<long long> ladd(omp_get_max_threads(),0);
 #pragma omp parallel for schedule(dynamic,4)
 for(int si=0;si<ns;si++){
  int tid=omp_get_thread_num();const Graph&sk=layer[11].reps[si];
  vector<pair<int,int>> miss;
  for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)if(!adj(const_cast<Graph&>(sk),i,j))miss.push_back({i,j});
  function<void(int,Graph&)> rec=[&](int pos,Graph&g){
   if(pos==(int)miss.size()){locals[tid].add(g);return;}
   rec(pos+1,g);
   auto [u,v]=miss[pos];
   if(deg(const_cast<Graph&>(g),u)<5&&deg(const_cast<Graph&>(g),v)<5&&!(g.a[u]&g.a[v])){
    add(g,u,v);ladd[tid]++;rec(pos+1,g);rem(g,u,v);
   }
  };
  Graph copy=sk;rec(0,copy);
  #pragma omp critical
  cerr<<"done skeleton "<<si<<" tid "<<tid<<" local "<<locals[tid].reps.size()<<"\n";
 }
 long long localtotal=0;for(auto &x:locals){localtotal+=x.reps.size();for(auto &g:x.reps)finals.add(g);}for(long long x:ladd)additions+=x;
 cerr<<"local dedup total "<<localtotal<<" final dedup count "<<finals.reps.size()<<" chord additions "<<additions<<"\n";
 ofstream out("/tmp/fc_ear_finals.g6");
 // output simple adjacency hex lines not g6 for now
 for(auto &g:finals.reps){for(int i=0;i<11;i++)out<<hex<<g.a[i]<<" ";out<<"\n";}
}
