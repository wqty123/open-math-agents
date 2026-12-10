#include <bits/stdc++.h>
using namespace std;const int NV=13,MAXB=11,MAXN=24;
int costof(int s){return s==3?2:s==4?5:9;}
int image(int mask,const array<int,13>&p){int z=0;for(int v=0;v<13;v++)if(mask>>v&1)z|=1<<p[v];return z;}
vector<int> core,cand,csz;
struct Iso{
 int n=0,adj[MAXN]={},col[MAXN]={},ma[MAXN],used=0;
 void build(const vector<int>&blocks,int addidx){
  n=13+blocks.size();for(int i=0;i<MAXN;i++){adj[i]=0;col[i]=0;}for(int i=0;i<13;i++)col[i]=0;
  for(int j=0;j<(int)blocks.size();j++){int u=13+j;col[u]=(j==addidx?2:1);for(int v=0;v<13;v++)if(blocks[j]>>v&1){adj[v]|=1<<u;adj[u]|=1<<v;}}
 }
 bool rec(int left){
  if(!left)return true;
  int best=-1,bn=999;
  for(int v=0;v<n;v++)if(ma[v]<0){
   int cnt=0,dv=__builtin_popcount((unsigned)adj[v]);
   for(int u=0;u<n;u++)if(!(used>>u&1)&&col[u]==col[v]&&__builtin_popcount((unsigned)adj[u])==dv)cnt++;
   if(cnt<bn){bn=cnt;best=v;if(cnt<=1)break;}
  }
  int v=best;
  for(int u=0;u<n;u++)if(!(used>>u&1)&&col[u]==col[v]&&__builtin_popcount((unsigned)adj[u])==__builtin_popcount((unsigned)adj[v])){
   bool ok=1;
   for(int x=0;x<n&&ok;x++)if(ma[x]>=0){
    bool e1=adj[v]>>x&1,e2=adj[u]>>ma[x]&1;if(e1!=e2)ok=0;
   }
   if(ok){ma[v]=u;used|=1<<u;if(rec(left-1))return true;used&=~(1<<u);ma[v]=-1;}
  }
  return false;
 }
 bool same(const vector<int>&ba,int ia,const vector<int>&bb,int ib){
  int saveadj[MAXN],savecol[MAXN];memcpy(saveadj,adj,sizeof(adj));memcpy(savecol,col,sizeof(col));
  build(ba,ia);int aa[MAXN],ac[MAXN];memcpy(aa,adj,sizeof(adj));memcpy(ac,col,sizeof(col));
  build(bb,ib);
  // compare this graph (target bb) to source aa; overwrite adjacency source only in rec arrays is messy, so implement source global hack
  int srcadj[MAXN],srccol[MAXN];memcpy(srcadj,aa,sizeof(aa));memcpy(srccol,ac,sizeof(ac));
  // copy target into adj/col then use rec2 nested lambda implementation
  for(int i=0;i<MAXN;i++)ma[i]=-1;used=0;
  // adj/col currently target; source stored in member-like local through static recursion function below
  function<bool(int,int*,int*)> go=[&](int left,int*sa,int*sc)->bool{
   if(!left)return true;
   int best=-1,bn=999;
   for(int v=0;v<n;v++)if(ma[v]<0){
    int cnt=0,dv=__builtin_popcount((unsigned)sa[v]);
    for(int u=0;u<n;u++)if(!(used>>u&1)&&col[u]==sc[v]&&__builtin_popcount((unsigned)adj[u])==dv)cnt++;
    if(cnt<bn){bn=cnt;best=v;if(cnt<=1)break;}
   }
   int v=best;
   for(int u=0;u<n;u++)if(!(used>>u&1)&&col[u]==sc[v]&&__builtin_popcount((unsigned)adj[u])==__builtin_popcount((unsigned)sa[v])){
    bool ok=1;
    for(int x=0;x<n&&ok;x++)if(ma[x]>=0){bool e1=sa[v]>>x&1,e2=adj[u]>>ma[x]&1;if(e1!=e2)ok=0;}
    if(ok){ma[v]=u;used|=1<<u;if(go(left-1,sa,sc))return true;used&=~(1<<u);ma[v]=-1;}
   }
   return false;
  };
  return go(n,srcadj,srccol);
 }
};
int main(int argc,char**argv){
 int ci=argc>1?atoi(argv[1]):0,perdepth=argc>2?atoi(argv[2]):30;
 ifstream cinf("/tmp/proofcert/reconstructed_clique6_cores.txt");string line;int row=-1;
 while(getline(cinf,line)){row++;if(row!=ci)continue;stringstream ss(line);string tag,cnt;int x;ss>>tag>>cnt;while(ss>>x)core.push_back(x);}
 int ccost=0,up0[169]={};for(int B:core){ccost+=costof(__builtin_popcount((unsigned)B));for(int a=0;a<13;a++)if(B>>a&1)for(int b=a+1;b<13;b++)if(B>>b&1)up0[a*13+b]=1;}
 for(int mask=0;mask<8192;mask++){int z=__builtin_popcount((unsigned)mask);if(z<3||z>5||ccost+costof(z)>23)continue;bool ok=1;for(int a=0;a<13&&ok;a++)if(mask>>a&1)for(int b=a+1;b<13;b++)if((mask>>b&1)&&up0[a*13+b])ok=0;if(ok){cand.push_back(mask);csz.push_back(z);}}
 vector<vector<int>> nodes;set<vector<int>> ns;
 ifstream nf("/tmp/core"+to_string(ci)+"_nodes.txt");
 while(getline(nf,line)){if(line.empty())continue;stringstream ss(line);vector<int>t;int x;while(ss>>x)t.push_back(x);nodes.push_back(t);ns.insert(t);}
 map<int,vector<vector<int>>> byd;for(auto&t:nodes)byd[t.size()].push_back(t);
 mt19937 rng(17+ci);vector<vector<int>> sample;
 for(auto&[d,v]:byd){shuffle(v.begin(),v.end(),rng);for(int i=0;i<(int)v.size()&&i<perdepth;i++)sample.push_back(v[i]);}
 long long states=0,miss=0,orbitsum=0,pairtests=0,positive=0;map<int,pair<long long,long long>> agg;
 for(auto tup:sample){
  if(tup.size()>=5)continue;
  int cost=ccost,up[169];memcpy(up,up0,sizeof(up));
  for(int x:tup){cost+=costof(csz[x]);int B=cand[x];for(int a=0;a<13;a++)if(B>>a&1)for(int b=a+1;b<13;b++)if(B>>b&1)up[a*13+b]=1;}
  vector<int> adds;
  for(int a=0;a<(int)cand.size();a++){if(binary_search(tup.begin(),tup.end(),a))continue;if(cost+costof(csz[a])>23)continue;bool ok=1;int B=cand[a];for(int x=0;x<13&&ok;x++)if(B>>x&1)for(int y=x+1;y<13;y++)if((B>>y&1)&&up[x*13+y])ok=0;if(!ok)continue;auto ch=tup;ch.insert(lower_bound(ch.begin(),ch.end(),a),a);if(!ns.count(ch))adds.push_back(a);}
  if(adds.empty())continue;
  vector<int> base;for(int x:tup)base.push_back(cand[x]);
  vector<int> par(adds.size());iota(par.begin(),par.end(),0);function<int(int)> find=[&](int x){return par[x]==x?x:par[x]=find(par[x]);};
  vector<string> sig(adds.size());
  for(int i=0;i<(int)adds.size();i++){
   int x=cand[adds[i]];vector<int> a,b;for(int B:core)a.push_back(__builtin_popcount((unsigned)(x&B)));for(int B:base)b.push_back(__builtin_popcount((unsigned)(x&B)));sort(a.begin(),a.end());sort(b.begin(),b.end());stringstream ss;ss<<__builtin_popcount((unsigned)x)<<":";for(int q:a)ss<<q;ss<<":";for(int q:b)ss<<q;sig[i]=ss.str();
  }
  Iso iso;
  for(int i=0;i<(int)adds.size();i++)for(int j=i+1;j<(int)adds.size();j++){
   if(find(i)==find(j)||sig[i]!=sig[j])continue;
   auto ba=core;for(int B:base)ba.push_back(B);ba.push_back(cand[adds[i]]);
   auto bb=core;for(int B:base)bb.push_back(B);bb.push_back(cand[adds[j]]);
   pairtests++;
   if(iso.same(ba,(int)ba.size()-1,bb,(int)bb.size()-1)){positive++;int x=find(i),y=find(j);if(x!=y)par[y]=x;}
  }
  int oc=0;for(int i=0;i<(int)adds.size();i++)if(find(i)==i)oc++;
  states++;miss+=adds.size();orbitsum+=oc;agg[tup.size()].first+=adds.size();agg[tup.size()].second+=oc;
 }
 cerr<<"FAST core"<<ci<<" states "<<states<<" missing "<<miss<<" orbits "<<orbitsum<<" ratio "<<(miss?double(orbitsum)/miss:1)<<" pairtests "<<pairtests<<" positive "<<positive<<"\n";
 for(auto&[d,p]:agg)cerr<<" depth"<<d<<" adds "<<p.first<<" orbits "<<p.second<<" ratio "<<double(p.second)/p.first<<"\n";
}
