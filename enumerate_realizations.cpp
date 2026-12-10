#include <bits/stdc++.h>
#define set nauty_set
#include <nauty/nauty.h>
#undef MAXN
using namespace std;using Mask=uint16_t;
struct Res{vector<Mask> blocks;array<int,13> perm;};
static Res canon13(vector<Mask> st){
 sort(st.begin(),st.end());int nb=st.size(),N=13+nb,m=SETWORDSNEEDED(N);
 vector<setword> g((size_t)m*N,0),cg((size_t)m*N,0);vector<int> lab(N),ptn(N),orbits(N);
 EMPTYGRAPH(g.data(),m,N);
 for(int j=0;j<nb;j++){int bv=13+j;for(int x=0;x<13;x++)if(st[j]&(1<<x))ADDONEEDGE(g.data(),x,bv,m);}
 for(int i=0;i<N;i++){lab[i]=i;ptn[i]=1;}ptn[12]=0;ptn[N-1]=0;
 DEFAULTOPTIONS_GRAPH(options);options.getcanon=TRUE;options.defaultptn=FALSE;statsblk stats;
 densenauty(g.data(),lab.data(),ptn.data(),orbits.data(),&options,&stats,m,N,cg.data());
 int inv[64]={};for(int i=0;i<N;i++)inv[lab[i]]=i;
 Res out;for(auto mm:st){Mask z=0;for(int x=0;x<13;x++)if(mm&(1<<x))z|=1<<inv[x];out.blocks.push_back(z);}sort(out.blocks.begin(),out.blocks.end());for(int i=0;i<13;i++)out.perm[i]=inv[i];return out;
}
static string keystr(vector<Mask> v){sort(v.begin(),v.end());string s;for(int i=0;i<(int)v.size();i++){if(i)s+=' ';s+=to_string(v[i]);}return s;}
static vector<int> decodeg6(string s){int n=s[0]-63,z=0;vector<int> a(n);for(int j=1;j<n;j++)for(int i=0;i<j;i++){int bit=(s[1+z/6]-63)>>(5-z%6)&1;z++;if(bit){a[i]|=1<<j;a[j]|=1<<i;}}return a;}
struct EnumSolver{
 int n,adj[11],cap[11],emin,emax;
 int cm[640],sz[640],cntc;uint64_t ce[640],epair[11][11];short mem[55][640];unsigned char mc[55];
 vector<vector<int>> sols;
 void addclique(int mask){
  if(cntc>=640)throw runtime_error("too many cliques");
  int c=cntc++;cm[c]=mask;sz[c]=__builtin_popcount(mask);uint64_t em=0;
  for(int i=0;i<n;i++)if(mask>>i&1)for(int j=i+1;j<n;j++)if(mask>>j&1)em|=epair[i][j];
  ce[c]=em;
  for(int e=0;e<55;e++)if(em>>e&1)mem[e][mc[e]++]=c;
 }
 void enumerate(int ad[11],int caps[11]){
  memcpy(adj,ad,sizeof(adj));memcpy(cap,caps,sizeof(int)*n);
  int eid[11][11],ne=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i]>>j&1)eid[i][j]=ne++;else eid[i][j]=-1;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)epair[i][j]=(adj[i]>>j&1)?(1ULL<<eid[i][j]):0;
  cntc=0;memset(mc,0,sizeof(mc));sols.clear();
  function<void(int,int,int)> gen2=[&](int next,int mask,int cand){
   int pc=__builtin_popcount(mask);if(pc>=2)addclique(mask);if(pc==5)return;
   while(cand){int b=cand&-cand;cand-=b;int x=__builtin_ctz(b);gen2(x+1,mask|b,cand&adj[x]&~((1<<(x+1))-1));}
  };gen2(0,0,(1<<n)-1);
  if(ne==0)return;
  uint64_t full=(1ULL<<ne)-1;unsigned char deg[11]={};vector<int> path;
  function<void(uint64_t,int)> rec=[&](uint64_t cov,int ex){
   if(sols.size()>2000)throw runtime_error("cover explosion");
   if(ex>emax)return;
   if(cov==full){if(ex>=emin&&ex<=emax){vector<int> z;for(int c:path)z.push_back(cm[c]);sols.push_back(z);}return;}
   uint64_t rem=(~cov)&full;int best=-1,bn=1000;
   while(rem){
    int e=__builtin_ctzll(rem);rem&=rem-1;int nn=0;
    for(int t=0;t<mc[e];t++){int c=mem[e][t];if(ce[c]&cov)continue;bool ok=1;for(int x=0;x<n;x++)if((cm[c]>>x&1)&&deg[x]>=cap[x]){ok=0;break;}if(ok)nn++;}
    if(nn==0)return;if(nn<bn){bn=nn;best=e;if(nn==1)break;}
   }
   vector<int> cand;
   for(int t=0;t<mc[best];t++){int c=mem[best][t];if(ce[c]&cov)continue;bool ok=1;for(int x=0;x<n;x++)if((cm[c]>>x&1)&&deg[x]>=cap[x]){ok=0;break;}if(ok)cand.push_back(c);}
   for(int c:cand){
    for(int x=0;x<n;x++)if(cm[c]>>x&1)deg[x]++;
    path.push_back(c);rec(cov|ce[c],ex+sz[c]-1);path.pop_back();
    for(int x=0;x<n;x++)if(cm[c]>>x&1)deg[x]--;
   }
  };rec(0,0);
 }
};
struct Wit{vector<int> caps,cliques;int support;string graph6;};
static string jsstr(string x){string o="\"";for(char c:x){if(c=='\\'||c=='\"')o+='\\';o+=c;}return o+"\"";}
static string jsarr(vector<int> v){string s="[";for(int i=0;i<(int)v.size();i++){if(i)s+=",";s+=to_string(v[i]);}return s+"]";}
int main(){
 map<int,vector<pair<string,string>>> inputs;
 for(string m:{"all3","one4","two4","one5"})inputs[8].push_back({m,"/tmp/joinpos8_canon.g6"});
 for(string m:{"all3","one4"})inputs[9].push_back({m,"/tmp/joinpos9_canon.g6"});
 for(string m:{"all3","one4"})inputs[10].push_back({m,"/tmp/joinpos10_canon.g6"});
 inputs[11].push_back({"all3","/tmp/joinpos11_canon.g6"});
 inputs[11].push_back({"all3","/tmp/g11_geo_allsup.g6"});
 // catalog canonical keys by depth+mode inferred from block sizes
 map<pair<int,string>,map<string,vector<Mask>>> cat;
 for(int n:{8,9,10,11}){
  string fn="/tmp/lowaudit/exactcrit_unified_d"+to_string(n)+".txt";ifstream in(fn);string line;
  while(getline(in,line)){istringstream is(line);int d,suphex;is>>d>>hex>>suphex>>dec;vector<Mask> ms(d);for(auto &x:ms)is>>x;
   vector<int> ss;for(auto x:ms)ss.push_back(__builtin_popcount(x));
   int c4=count(ss.begin(),ss.end(),4),c5=count(ss.begin(),ss.end(),5);string mode=c5?"one5":(c4==2?"two4":(c4==1?"one4":"all3"));
   auto key=canon13(ms).blocks;cat[{n,mode}][keystr(key)]=key;
  }
 }
 long long totalcovers=0;map<pair<int,string>,map<string,Wit>> realized;map<pair<int,string>,long long> coversum;
 for(auto &di:inputs){
  int n=di.first;
  for(auto &[mode,file]:di.second){
   ifstream in(file);string s;
   while(in>>s){
    auto h=decodeg6(s);int g[11]={};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!(h[i]>>j&1)){g[i]|=1<<j;g[j]|=1<<i;}
    vector<vector<int>> assignments;
    if(mode=="all3")assignments.push_back(vector<int>(n,3));
    if(mode=="one4")for(int i=0;i<n;i++){vector<int> v(n,3);v[i]=4;assignments.push_back(v);}
    if(mode=="two4")for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){vector<int> v(n,3);v[i]=v[j]=4;assignments.push_back(v);}
    if(mode=="one5")for(int i=0;i<n;i++){vector<int> v(n,3);v[i]=5;assignments.push_back(v);}
    for(auto caps:assignments){
     int S=accumulate(caps.begin(),caps.end(),0);EnumSolver sol;sol.n=n;sol.emin=S-13;sol.emax=S;int ca[11]={};copy(caps.begin(),caps.end(),ca);
     sol.enumerate(g,ca);
     for(auto cover:sol.sols){
      totalcovers++;coversum[{n,mode}]++;
      vector<Mask> bm(n,0);int pt=0;
      for(int cm:cover){for(int i=0;i<n;i++)if(cm>>i&1)bm[i]|=1<<pt;pt++;}
      for(int i=0;i<n;i++)while(__builtin_popcount(bm[i])<caps[i])bm[i]|=1<<pt,pt++;
      if(pt>13)continue;
      auto key=canon13(bm).blocks;string ks=keystr(key);
      auto &mp=realized[{n,mode}];
      if(!mp.count(ks))mp[ks]={caps,cover,pt,s};
     }
    }
   }
  }
 }
 cerr<<"totalcovers "<<totalcovers<<"\n";
 long long missing=0,extra=0,totalkeys=0;
 
 for(auto &cm:cat){
  auto dm=cm.first;auto &cp=cm.second;auto &rp=realized[dm];
  long long hit=0;for(auto &kv:cp)if(rp.count(kv.first))hit++;
  cerr<<"n"<<dm.first<<" "<<dm.second<<" catalogkeys "<<cp.size()<<" realized "<<rp.size()<<" hit "<<hit<<"\n";
  missing+=cp.size()-hit;
  for(auto &kv:rp)if(!cp.count(kv.first))extra++;
  totalkeys+=rp.size();
 }
 cerr<<"total realizedkeys "<<totalkeys<<" missing "<<missing<<" extra "<<extra<<"\n";
 for(auto &dm:realized){
  for(auto &kv:dm.second){
   auto &w=kv.second;
   cout<<"{\"n\":"<<dm.first.first<<",\"mode\":\""<<dm.first.second<<"\",\"key\":\""<<kv.first<<"\",\"graph6\":"<<jsstr(w.graph6)<<",\"caps\":"<<jsarr(w.caps)<<",\"cliques\":"<<jsarr(w.cliques)<<",\"support\":"<<w.support<<"}\n";
  }
 }
}
