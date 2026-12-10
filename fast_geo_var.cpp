#include <bits/stdc++.h>
using namespace std;
// usage: fast_geo_var n capmode
// capmode examples: all3, one4, two4, one5. Reads canonical complement graph H and reports it if
// some assignment of enlarged capacities admits a support 10..13 exact geometric cover.
struct Solver{
 int n,adj[11],cap[11],emin,emax;
 int cm[640],sz[640],cntc;uint64_t ce[640],epair[11][11];short mem[55][640];unsigned char mc[55];
 void addclique(int mask){
  if(cntc>=640)throw runtime_error("too many cliques");
  int c=cntc++;cm[c]=mask;sz[c]=__builtin_popcount(mask);uint64_t em=0;
  for(int i=0;i<n;i++)if(mask>>i&1)for(int j=i+1;j<n;j++)if(mask>>j&1)em|=epair[i][j];
  ce[c]=em;
  for(int e=0;e<55;e++)if(em>>e&1)mem[e][mc[e]++]=c;
 }
 bool solvecap(int ad[11],int caps[11]){
  memcpy(adj,ad,sizeof(adj));memcpy(cap,caps,sizeof(int)*n);
  int eid[11][11],edges[55][2],ne=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i]>>j&1){eid[i][j]=ne;edges[ne][0]=i;edges[ne][1]=j;ne++;}else eid[i][j]=-1;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)epair[i][j]=(adj[i]>>j&1)?(1ULL<<eid[i][j]):0;
  cntc=0;memset(mc,0,sizeof(mc));
  function<void(int,int)> gen=[&](int next,int mask){
   int pc=__builtin_popcount(mask);
   if(pc>=2)addclique(mask);
   if(pc==5)return;
   int start=mask?next:0;
   // candidates are vertices after the last chosen vertex, adjacent to all current clique vertices
  };
  function<void(int,int,int)> gen2=[&](int next,int mask,int cand){
   int pc=__builtin_popcount(mask);
   if(pc>=2)addclique(mask);
   if(pc==5)return;
   while(cand){
    int b=cand&-cand;cand-=b;int x=__builtin_ctz(b);
    gen2(x+1,mask|b,cand&adj[x]&~((1<<(x+1))-1));
   }
  };
  gen2(0,0,(1<<n)-1);
  // reject shadow K6 in G
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)for(int e=d+1;e<n;e++)for(int f=e+1;f<n;f++){
   int vs[6]={a,b,c,d,e,f};bool k6=true;
   for(int x=0;x<6&&k6;x++)for(int y=x+1;y<6;y++)if(!(adj[vs[x]]>>vs[y]&1))k6=false;
   if(k6)return false;
  }
  if(ne==0)return false;
  uint64_t full=(1ULL<<ne)-1;unsigned char deg[11]={};
  function<bool(uint64_t,int)> rec=[&](uint64_t cov,int ex)->bool{
   if(ex>emax)return false;
   if(cov==full)return ex>=emin&&ex<=emax;
   uint64_t rem=(~cov)&full;int best=-1,bn=1000;
   while(rem){
    int e=__builtin_ctzll(rem);rem&=rem-1;int nn=0;
    for(int t=0;t<mc[e];t++){
     int c=mem[e][t];if(ce[c]&cov)continue;bool ok=1;
     for(int x=0;x<n;x++)if((cm[c]>>x&1)&&deg[x]>=cap[x]){ok=0;break;}
     if(ok)nn++;
    }
    if(nn==0)return false;
    if(nn<bn){bn=nn;best=e;if(nn==1)break;}
   }
   vector<int> cand;
   for(int t=0;t<mc[best];t++){
    int c=mem[best][t];if(ce[c]&cov)continue;bool ok=1;
    for(int x=0;x<n;x++)if((cm[c]>>x&1)&&deg[x]>=cap[x]){ok=0;break;}
    if(ok)cand.push_back(c);
   }
   for(int c:cand){
    for(int x=0;x<n;x++)if(cm[c]>>x&1)deg[x]++;
    if(rec(cov|ce[c],ex+sz[c]-1))return true;
    for(int x=0;x<n;x++)if(cm[c]>>x&1)deg[x]--;
   }
   return false;
  };
  return rec(0,0);
 }
};
int main(int argc,char**argv){
 int n=atoi(argv[1]);string mode=argv[2];ios::sync_with_stdio(false);cin.tie(nullptr);string s;long long total=0,pos=0;
 while(cin>>s){
  if((int)s[0]-63!=n)continue;int h[11]={};int z=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){int bit=(s[1+z/6]-63)>>(5-z%6)&1;z++;if(bit){h[i]|=1<<j;h[j]|=1<<i;}}
  int g[11]={};for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!(h[i]>>j&1)){g[i]|=1<<j;g[j]|=1<<i;}
  vector<vector<int>> assignments;
  if(mode=="all3")assignments.push_back(vector<int>(n,3));
  else if(mode=="one4")for(int i=0;i<n;i++){vector<int> v(n,3);v[i]=4;assignments.push_back(v);}
  else if(mode=="two4")for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){vector<int> v(n,3);v[i]=v[j]=4;assignments.push_back(v);}
  else if(mode=="one5")for(int i=0;i<n;i++){vector<int> v(n,3);v[i]=5;assignments.push_back(v);}
  else throw runtime_error("bad mode");
  bool ok=false;
  for(auto&v:assignments){
   int S=accumulate(v.begin(),v.end(),0);
   Solver sol;sol.n=n;sol.emin=S-13;sol.emax=S;
   int caps[11]={};copy(v.begin(),v.end(),caps);
   if(sol.solvecap(g,caps)){ok=true;break;}
  }
  total++;if(ok){pos++;cout<<s<<"\n";}
 }
 cerr<<"total "<<total<<" positive "<<pos<<"\n";
}
