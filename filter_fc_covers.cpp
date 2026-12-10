#include <bits/stdc++.h>
using namespace std;
vector<int> decode(string s){
 int n=s[0]-63;vector<int> adj(n,0);int z=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++){
  int ch=s[1+z/6]-63;int bit=(ch>>(5-z%6))&1;z++;
  if(bit){adj[i]|=1<<j;adj[j]|=1<<i;}
 }
 return adj;
}
int main(){
 string s;long long total=0,any=0,validsum=0;map<int,int> dist;set<string> positives;
 while(cin>>s){
  auto h=decode(s);int n=11;total++;
  int adj[11]={};
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!(h[i]>>j&1)){adj[i]|=1<<j;adj[j]|=1<<i;}
  vector<pair<int,int>> edges;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i]>>j&1)edges.push_back({i,j});
  int ne=edges.size();map<pair<int,int>,int> eid;for(int i=0;i<ne;i++)eid[edges[i]]=i;
  vector<vector<pair<int,uint64_t>>> cl(ne);uint64_t full=(1ULL<<ne)-1;
  for(int sm=1;sm<(1<<n);sm++){
   int sz=__builtin_popcount(sm);if(sz<2||sz>5)continue;bool ok=1;
   for(int a=0;a<n&&ok;a++)if(sm>>a&1)for(int b=a+1;b<n;b++)if((sm>>b&1)&&!(adj[a]>>b&1))ok=false;
   if(!ok)continue;uint64_t em=0;
   for(int a=0;a<n;a++)if(sm>>a&1)for(int b=a+1;b<n;b++)if(sm>>b&1)em|=1ULL<<eid[{min(a,b),max(a,b)}];
   for(int a=0;a<n;a++)if(sm>>a&1)for(int b=a+1;b<n;b++)if(sm>>b&1)cl[eid[{min(a,b),max(a,b)}]].push_back({sm,em});
  }
  int deg[11]={};long long valid=0;
  function<void(uint64_t,int,int)> rec=[&](uint64_t cov,int cnt,int inc){
   if(cov==full){int sup=cnt+33-inc;if(sup>=12&&sup<=13)valid++;return;}
   int ei=__builtin_ctzll((~cov)&full);
   for(auto z:cl[ei]){
    if(z.first<0)continue;uint64_t em=z.second;int sm=z.first;
    if(em&cov)continue;bool ok=1;int add=0;
    for(int a=0;a<n;a++)if(sm>>a&1){if(deg[a]>=3)ok=false;}
    if(!ok)continue;
    for(int a=0;a<n;a++)if(sm>>a&1)deg[a]++;
    rec(cov|em,cnt+1,inc+__builtin_popcount(sm));
    for(int a=0;a<n;a++)if(sm>>a&1)deg[a]--;
   }
  };
  rec(0,0,0);
  dist[valid]++;validsum+=valid;if(valid){any++;positives.insert(s);}
 }
 cerr<<"total "<<total<<" positivegraphs "<<any<<" validsum "<<validsum<<" dist";for(auto x:dist)cerr<<" "<<x.first<<":"<<x.second;cerr<<"\n";
 for(auto &x:positives)cout<<x<<"\n";
}
