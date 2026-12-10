#include <bits/stdc++.h>
using namespace std;
struct Solver{
 int n,K,adj[11];vector<int> vcl[11];uint32_t seen[7][2048];unsigned char val[7][2048];uint32_t gen=1;
 void init(int a[11],int nn,int kk){
  n=nn;K=kk;memcpy(adj,a,sizeof(adj));for(int i=0;i<n;i++)vcl[i].clear();
  function<void(int,int)> gg=[&](int start,int mask){
   int pc=__builtin_popcount(mask);
   if(pc>=2)for(int x=0;x<n;x++)if(mask>>x&1)vcl[x].push_back(mask);
   if(pc==n)return;
   for(int x=start;x<n;x++)if((mask&~adj[x])==0)gg(x+1,mask|(1<<x));
  };gg(0,0);
 }
 bool cover(int mask,int k){
  if(__builtin_popcount(mask)<=k)return true;
  if(k<=0)return false;
  if(seen[k][mask]==gen)return val[k][mask];
  int v=__builtin_ctz(mask);bool ok=false;
  for(int c:vcl[v])if((c&mask)==c&&cover(mask&~c,k-1)){ok=true;break;}
  if(!ok&&cover(mask&~(1<<v),k-1))ok=true;
  seen[k][mask]=gen;val[k][mask]=ok;return ok;
 }
 bool exactcrit(){
  gen++;int full=(1<<n)-1;
  if(!cover(full,K))return false;
  if(cover(full,K-1))return false;
  for(int x=0;x<n;x++)if(!cover(full&~(1<<x),K-1))return false;
  return true;
 }
};
int main(int argc,char**argv){int n=atoi(argv[1]),k=atoi(argv[2]);ios::sync_with_stdio(false);cin.tie(nullptr);string s;long long total=0,pos=0;Solver sol;
 while(cin>>s){int nn=s[0]-63;if(nn!=n)continue;int a[11]={};int z=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int bit=(s[1+z/6]-63)>>(5-z%6)&1;z++;if(bit){a[i]|=1<<j;a[j]|=1<<i;}}
  total++;sol.init(a,n,k);if(sol.exactcrit()){pos++;cout<<s<<"\n";}
 }
 cerr<<"n "<<n<<" k "<<k<<" total "<<total<<" crit "<<pos<<"\n";
}
