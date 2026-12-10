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
struct Cov{int sm;uint64_t em;};
int main(){
 vector<vector<Mask>> rows;string line;
 while(getline(cin,line)){if(line.empty())continue;istringstream is(line);int d,sup;is>>d>>hex>>sup>>dec;vector<Mask> ms(d);for(int i=0;i<d;i++)is>>ms[i];rows.push_back(ms);}
 map<vector<Mask>,bool> catkeys;for(auto &ms:rows)catkeys[canon13(ms).blocks]=1;
 long long totalvalid=0,hit=0,miss=0,distincthitkeys=0;map<vector<Mask>,bool> genkeys;vector<int> misses;map<int,int> validdist,hitdist;
 for(int ri=0;ri<(int)rows.size();ri++){
  auto ms=rows[ri];int n=ms.size();
  int adj[11]={};vector<pair<int,int>> edges;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(ms[i]&ms[j]){adj[i]|=1<<j;adj[j]|=1<<i;}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i]>>j&1)edges.push_back({i,j});
  int ne=edges.size();map<pair<int,int>,int> eid;for(int i=0;i<ne;i++)eid[edges[i]]=i;
  vector<vector<Cov>> cl(ne);uint64_t full=(ne==64?~0ULL:((1ULL<<ne)-1));
  for(int sm=1;sm<(1<<n);sm++){
   int sz=__builtin_popcount(sm);if(sz<2||sz>5)continue;bool ok=1;
   for(int a=0;a<n&&ok;a++)if(sm>>a&1)for(int b=a+1;b<n;b++)if((sm>>b&1)&&!(adj[a]>>b&1))ok=false;
   if(!ok)continue;
   uint64_t em=0;for(int a=0;a<n;a++)if(sm>>a&1)for(int b=a+1;b<n;b++)if(sm>>b&1)em|=1ULL<<eid[{min(a,b),max(a,b)}];
   for(int a=0;a<n;a++)if(sm>>a&1)for(int b=a+1;b<n;b++)if(sm>>b&1)cl[eid[{min(a,b),max(a,b)}]].push_back({sm,em});
  }
  vector<vector<int>> sol;vector<int> cur;int deg[11]={};
  function<void(uint64_t)> rec=[&](uint64_t cov){
   if(cov==full){sol.push_back(cur);return;}
   uint64_t rem=(~cov)&full;int ei=__builtin_ctzll(rem);
   for(auto z:cl[ei]){
    if(z.em&cov)continue;bool ok=1;for(int a=0;a<n;a++)if((z.sm>>a&1)&&deg[a]>=3)ok=false;
    if(!ok)continue;
    for(int a=0;a<n;a++)if(z.sm>>a&1)deg[a]++;
    cur.push_back(z.sm);rec(cov|z.em);
    cur.pop_back();for(int a=0;a<n;a++)if(z.sm>>a&1)deg[a]--;
   }
  };
  rec(0);
  int valid=0,rowhit=0;
  for(auto &cover:sol){
   int N=cover.size(),S=0;for(int x:cover)S+=__builtin_popcount(x);
   int sup=N+33-S;if(sup<12||sup>13)continue;
   valid++;
   vector<Mask> bm(n,0);int nv=0;
   for(int cm:cover){for(int i=0;i<n;i++)if(cm>>i&1)bm[i]|=1<<nv;nv++;}
   for(int i=0;i<n;i++)while(__builtin_popcount(bm[i])<3){bm[i]|=1<<nv;nv++;}
   if(nv!=sup){cerr<<"support mismatch\n";return 3;}
   auto key=canon13(bm).blocks;genkeys[key]=1;
   if(catkeys.count(key))rowhit++;
  }
  totalvalid+=valid;hit+=rowhit;validdist[valid]++;hitdist[rowhit]++;
  if(valid&&!rowhit)misses.push_back(ri);
 }
 distincthitkeys=genkeys.size();
 cerr<<"rows "<<rows.size()<<" catalogkeys "<<catkeys.size()<<" totalvalid "<<totalvalid<<" hits "<<hit<<" missrows "<<misses.size()<<" generatedkeys "<<distincthitkeys<<" validdist";
 for(auto x:validdist)cerr<<" "<<x.first<<":"<<x.second;
 cerr<<" hitdist";for(auto x:hitdist)cerr<<" "<<x.first<<":"<<x.second;
 cerr<<" misses";for(int x:misses)cerr<<" "<<x;cerr<<"\n";
}
