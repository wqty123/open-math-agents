#include <bits/stdc++.h>
using namespace std;
struct C{int m,sz,cost;bitset<78> pb;};
int costof(int s){return s==3?2:s==4?5:9;}
bitset<78> pbset(int m){bitset<78> z;int idx=0;for(int a=0;a<13;a++)for(int b=a+1;b<13;b++,idx++)if((m>>a&1)&&(m>>b&1))z.set(idx);return z;}
int imageMask(int m,vector<int>&p){int z=0;for(int v=0;v<13;v++)if(m>>v&1)z|=1<<p[v];return z;}
struct HV{size_t operator()(vector<int> const&x)const{size_t h=0;for(int z:x)h=h*1315423911u+z;return h;}};
bool hasK6(vector<int>&adj,int n){
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)for(int e=d+1;e<n;e++)for(int f=e+1;f<n;f++){
  int z[6]={a,b,c,d,e,f};bool ok=1;
  for(int i=0;i<6&&ok;i++)for(int j=i+1;j<6;j++)if(!(adj[z[i]]>>z[j]&1))ok=false;
  if(ok)return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc<7){cerr<<"usage core5 automfile\n";return 2;}
 vector<int> core;for(int i=1;i<=5;i++)core.push_back(atoi(argv[i]));
 ifstream af(argv[6]);int na;af>>na;vector<vector<int>> perms(na,vector<int>(13));for(int i=0;i<na;i++)for(int j=0;j<13;j++)af>>perms[i][j];
 int ccost=0;bitset<78> cused;for(int B:core){ccost+=costof(__builtin_popcount(B));cused|=pbset(B);}
 vector<C> ca;
 for(int m=0;m<(1<<13);m++){
  int sz=__builtin_popcount(m);if(sz<3||sz>5)continue;int co=costof(sz);if(ccost+co>23)continue;auto q=pbset(m);if((q&cused).none())ca.push_back({m,sz,co,q});
 }
 int nc=ca.size();unordered_map<int,int> pos;for(int i=0;i<nc;i++)pos[ca[i].m]=i;
 vector<vector<uint16_t>> img(na,vector<uint16_t>(nc));
 for(int pi=0;pi<na;pi++)for(int ci=0;ci<nc;ci++)img[pi][ci]=pos[imageMask(ca[ci].m,perms[pi])];
 int maxd=min(6,(23-ccost)/2);
 unordered_set<vector<int>,HV> nodes;vector<vector<int>> q;nodes.insert({});q.push_back({});
 long long attempts=0,direct=0,indirect=0;array<long long,8> by{};long long supp=0;
 auto canon=[&](vector<int> x){
  vector<int> best;bool first=true;
  for(int pi=0;pi<na;pi++){
   vector<int> z;for(int a:x)z.push_back(img[pi][a]);sort(z.begin(),z.end());
   if(first||z<best){best=z;first=false;}
  }
  return best;
 };
 auto t0=chrono::steady_clock::now();
 for(size_t qi=0;qi<q.size();qi++){
  auto st=q[qi];int dep=st.size();by[dep]++;
  bitset<78> used=cused;int cost=ccost,sup=0;for(int B:core)sup|=B;
  vector<int> adj(11,0),ms=core;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)adj[i]|=1<<j,adj[j]|=1<<i;
  for(int x:st){auto &z=ca[x];used|=z.pb;cost+=z.cost;sup|=z.m;ms.push_back(z.m);}
  for(int ii=5;ii<(int)ms.size();ii++)for(int jj=0;jj<ii;jj++)if(ms[ii]&ms[jj])adj[ii]|=1<<jj,adj[jj]|=1<<ii;
  if(sup>=0 && __builtin_popcount(sup)>=12)supp++;
  if(dep>=maxd)continue;
  for(int a=0;a<nc;a++){
   if(find(st.begin(),st.end(),a)!=st.end())continue;
   auto &x=ca[a];if(cost+x.cost>23||(used&x.pb).any())continue;
   int posn=5+dep,am=0;for(int j=0;j<posn;j++)if(x.m&ms[j])am|=1<<j;
   auto na=adj;na[posn]=am;for(int j=0;j<posn;j++)if(am>>j&1)na[j]|=1<<posn;
   if(hasK6(na,posn+1))continue;
   attempts++;
   vector<int> ch=st;ch.push_back(a);sort(ch.begin(),ch.end());
   if(nodes.count(ch)){direct++;continue;}
   indirect++;
   auto caN=canon(ch);
   if(!nodes.count(caN)){nodes.insert(caN);q.push_back(caN);}
  }
 }
 double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 cerr<<"cand "<<nc<<" perms "<<na<<" maxd "<<maxd<<" nodes "<<nodes.size()<<" attempts "<<attempts<<" direct "<<direct<<" indirect "<<indirect<<" supportvalid "<<supp<<" time "<<sec<<" by";
 for(int i=0;i<=maxd;i++)cerr<<" "<<by[i];cerr<<"\n";
}
