#include <bits/stdc++.h>
using namespace std;
struct Graph{int a[11];};
static inline Graph decodeg(const string&s){Graph g{};int n=s[0]-63,z=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int bit=(s[1+z/6]-63)>>(5-z%6)&1;z++;if(bit){g.a[i]|=1<<j;g.a[j]|=1<<i;}}return g;}
struct Solver{
 int adj[11]; uint64_t epair[11][11]; int ne;
 int cm[640],sz[640],cntc=0; uint64_t ce[640];
 short mem[55][640]; unsigned char mc[55];
 void addclique(int mask){
  int c=cntc++;cm[c]=mask;sz[c]=__builtin_popcount(mask);uint64_t em=0;
  for(int i=0;i<11;i++)if(mask>>i&1)for(int j=i+1;j<11;j++)if(mask>>j&1)em|=epair[i][j];
  ce[c]=em;
  for(int e=0;e<55;e++)if(em>>e&1)mem[e][mc[e]++]=c;
 }
 void gen(int v,int mask,int cand){
  if(mask){
   int pc=__builtin_popcount(mask);
   if(pc>=2)addclique(mask);
   if(pc==5)return;
  }
  while(cand){
   int b=cand&-cand;cand-=b;int x=__builtin_ctz(b);
   if((mask&~adj[x])==0)gen(x+1,mask|b,cand&adj[x]&~((1<<(x+1))-1));
  }
 }
 void init(int ad[11]){
  memcpy(adj,ad,sizeof(adj));ne=0;cntc=0;memset(mc,0,sizeof(mc));
  for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)epair[i][j]=(adj[i]>>j&1)?(1ULL<<(i*11+j)):0;
  // note edge ids are i*11+j, sparse indexing up to109 is not acceptable; remap below
 }
 bool solve(int ad[11]){
  memcpy(adj,ad,sizeof(adj));
  int eid[11][11];int edges[55][2];ne=0;
  for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)if(adj[i]>>j&1){eid[i][j]=ne;edges[ne][0]=i;edges[ne][1]=j;ne++;}else eid[i][j]=-1;
  for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)epair[i][j]=(adj[i]>>j&1)?(1ULL<<eid[i][j]):0;
  cntc=0;memset(mc,0,sizeof(mc));
  // generate cliques size2..5, vertices increasing via simple recursion over candidates
  function<void(int,int,int)> gen2=[&](int next,int mask,int cand){
   int pc=__builtin_popcount(mask);
   if(pc>=2)addclique(mask);
   if(pc==5)return;
   while(cand){
    int b=cand&-cand;cand-=b;int x=__builtin_ctz(b);
    gen2(x+1,mask|b,cand&adj[x]&~((1<<(x+1))-1));
   }
  };
  gen2(0,0,(1<<11)-1);
  // reject shadow K6 in G: six pairwise-intersecting primal blocks belong to high-clique branch
  for(int a=0;a<11;a++)for(int b=a+1;b<11;b++)for(int c=b+1;c<11;c++)for(int d=c+1;d<11;d++)for(int e=d+1;e<11;e++)for(int f=e+1;f<11;f++){
   int vs[6]={a,b,c,d,e,f};bool k6=true;
   for(int x=0;x<6&&k6;x++)for(int y=x+1;y<6;y++)if(!(adj[vs[x]]>>vs[y]&1))k6=false;
   if(k6)return false;
  }
  if(ne==0)return false;
  uint64_t full=(1ULL<<ne)-1;
  unsigned char deg[11]={};
  // dynamic exact cover, stop at first excess 20/21
  function<bool(uint64_t,int)> rec=[&](uint64_t cov,int ex)->bool{
   if(ex>21)return false;
   if(cov==full)return ex==20||ex==21;
   uint64_t rem=(~cov)&full;
   int best=-1,bn=1000;short cand[640];
   while(rem){
    int e=__builtin_ctzll(rem);rem&=rem-1;
    int nn=0;
    for(int t=0;t<mc[e];t++){
     int c=mem[e][t];if(ce[c]&cov)continue;bool ok=1;
     for(int x=0;x<11;x++)if((cm[c]>>x&1)&&deg[x]>=3){ok=0;break;}
     if(ok)cand[nn++]=c;
    }
    if(nn==0)return false;
    if(nn<bn){bn=nn;best=e;copy(cand,cand+nn,cand+640-640); if(nn==1)break;}
   }
   // recollect candidates for best because copy line above is identity placeholder
   int nn=0;
   for(int t=0;t<mc[best];t++){
    int c=mem[best][t];if(ce[c]&cov)continue;bool ok=1;
    for(int x=0;x<11;x++)if((cm[c]>>x&1)&&deg[x]>=3){ok=0;break;}
    if(ok)cand[nn++]=c;
   }
   for(int ii=0;ii<nn;ii++){
    int c=cand[ii];
    for(int x=0;x<11;x++)if(cm[c]>>x&1)deg[x]++;
    if(rec(cov|ce[c],ex+sz[c]-1))return true;
    for(int x=0;x<11;x++)if(cm[c]>>x&1)deg[x]--;
   }
   return false;
  };
  return rec(0,0);
 }
};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string s;long long total=0,pos=0;
 while(cin>>s){auto h=decodeg(s);int g[11]={};
  for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)if(!(h.a[i]>>j&1)){g[i]|=1<<j;g[j]|=1<<i;}
  Solver sol;total++;
  if(sol.solve(g)){pos++;cout<<s<<"\n";}
  if(total%100000==0)cerr<<"progress "<<total<<" pos "<<pos<<"\n";
 }
 cerr<<"total "<<total<<" positive "<<pos<<"\n";
}
