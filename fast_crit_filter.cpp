#include <bits/stdc++.h>
using namespace std;
struct Graph{int a[11];};
static inline Graph decodeg(const string&s){Graph g{};int n=s[0]-63,z=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int bit=(s[1+z/6]-63)>>(5-z%6)&1;z++;if(bit){g.a[i]|=1<<j;g.a[j]|=1<<i;}}return g;}
struct CritSolver{
 int adj[11]; vector<int> vcl[11];
 uint32_t seen[7][2048]; unsigned char val[7][2048]; uint32_t gen=0;
 void init(int a[11]){
  memcpy(adj,a,sizeof(adj));for(int i=0;i<11;i++)vcl[i].clear();
  function<void(int,int)> recgen=[&](int next,int mask){
   if(mask&&next>=11)return;
  };
  // enumerate cliques recursively, all sizes >=2
  function<void(int,int)> gg=[&](int start,int mask){
   int pc=__builtin_popcount(mask);
   if(pc>=2)for(int x=0;x<11;x++)if(mask>>x&1)vcl[x].push_back(mask);
   if(pc==11)return;
   for(int x=start;x<11;x++){
    if((mask&~adj[x])==0)gg(x+1,mask|(1<<x));
   }
  };
  gg(0,0);
 }
 bool cover(int mask,int k){
  if(__builtin_popcount(mask)<=k)return true;
  if(k<=0)return false;
  if(seen[k][mask]==gen)return val[k][mask];
  int v=__builtin_ctz(mask);
  bool ok=false;
  // larger cliques first
  for(int c:vcl[v])if((c&mask)==c&&cover(mask&~c,k-1)){ok=true;break;}
  if(!ok&&cover(mask&~(1<<v),k-1))ok=true;
  seen[k][mask]=gen;val[k][mask]=ok;return ok;
 }
 bool exactcrit(){
  gen++;int full=(1<<11)-1;
  if(!cover(full,6))return false;
  if(cover(full,5))return false;
  for(int x=0;x<11;x++)if(!cover(full&~(1<<x),5))return false;
  return true;
 }
};
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);string s;long long total=0,pos=0;CritSolver sol;
 while(cin>>s){auto h=decodeg(s);total++;sol.init(h.a);if(sol.exactcrit()){pos++;cout<<s<<"\n";}if(total%100000==0)cerr<<"progress "<<total<<" pos "<<pos<<"\n";}
 cerr<<"total "<<total<<" crit "<<pos<<"\n";
}
