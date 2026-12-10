#include <bits/stdc++.h>
using namespace std;using u64=unsigned long long;
struct Graph{int n=11;u64 a[11]={};};
static bool adj(const Graph&g,int u,int v){return (g.a[u]>>v)&1;}
static int deg(const Graph&g,int u){return __builtin_popcountll(g.a[u]);}
static Graph decg6(string s){Graph g;int z=0;for(int j=1;j<11;j++)for(int i=0;i<j;i++){int ch=s[1+z/6]-63;if((ch>>(5-z%6))&1){g.a[i]|=1ull<<j;g.a[j]|=1ull<<i;}z++;}return g;}
static u64 inv(const Graph&g){
 u64 h=1469598103934665603ull;auto mix=[&](u64 x){h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);};
 vector<int>d(11);for(int i=0;i<11;i++)d[i]=deg(g,i);auto dd=d;sort(dd.begin(),dd.end());for(int x:dd)mix(x);
 vector<array<int,8>> sig(11);for(auto &x:sig)x.fill(0);
 for(int i=0;i<11;i++){int z=0;sig[i][z++]=d[i];vector<int> nb;for(int j=0;j<11;j++)if(adj(g,i,j))nb.push_back(d[j]);sort(nb.begin(),nb.end());for(int x:nb)sig[i][z++]=x;}
 sort(sig.begin(),sig.end());for(auto x:sig)for(int y:x)mix(y);return h;
}
static bool isoRec(const Graph&A,const Graph&B,int mp[11],u64 used,int depth){
 if(depth==11)return true;int bx=-1,bc=99;u64 bcand=0;
 for(int x=0;x<11;x++)if(mp[x]<0){u64 cand=0;for(int y=0;y<11;y++)if(!(used>>y&1)&&deg(A,x)==deg(B,y)){bool ok=true;for(int z=0;z<11&&ok;z++)if(mp[z]>=0&&adj(A,x,z)!=adj(B,y,mp[z]))ok=false;if(ok)cand|=1ull<<y;}int c=__builtin_popcountll(cand);if(c<bc){bc=c;bx=x;bcand=cand;}}
 if(!bc)return false;for(int y=0;y<11;y++)if(bcand>>y&1){mp[bx]=y;if(isoRec(A,B,mp,used|(1ull<<y),depth+1))return true;mp[bx]=-1;}return false;
}
static bool iso(const Graph&A,const Graph&B){int mp[11];for(int i=0;i<11;i++)mp[i]=-1;return isoRec(A,B,mp,0,0);}
struct Index{unordered_map<u64,vector<int>> b;vector<Graph> r;void add(Graph&g){b[inv(g)].push_back(r.size());r.push_back(g);}bool find(Graph&g){auto it=b.find(inv(g));if(it==b.end())return false;for(int ix:it->second)if(iso(r[ix],g))return true;return false;}};
int main(){
 Index gen;string line;int gn=0;while(getline(cin,line)){istringstream ss(line);Graph g;for(int i=0;i<11;i++)ss>>hex>>g.a[i];gen.add(g);gn++;}
 cerr<<"gen "<<gn<<"\n";
 ifstream in("/tmp/g11conn_exactcrit.g6");int total=0,tf=0,hit=0,miss=0;vector<string> missing;
 while(in>>line){Graph g=decg6(line);bool tri=false;for(int i=0;i<11&&!tri;i++)for(int j=i+1;j<11&&!tri;j++)if(adj(g,i,j)&&(g.a[i]&g.a[j]))tri=true;if(tri)continue;tf++;if(gen.find(g))hit++;else{miss++;if(missing.size()<30)missing.push_back(line);}total++;}
 cerr<<"tf "<<tf<<" hit "<<hit<<" miss "<<miss<<"\n";for(auto &x:missing)cout<<x<<"\n";
}
