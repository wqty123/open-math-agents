#include <bits/stdc++.h>
using namespace std;
struct G{int n,a[10];};
G decodeg(const string&s){G g{};g.n=s[0]-63;int n=g.n,z=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int bit=(s[1+z/6]-63)>>(5-z%6)&1;z++;if(bit){g.a[i]|=1<<j;g.a[j]|=1<<i;}}return g;}
bool coverk(G&g,int mask,int k){
 vector<int> cl;int nn=__builtin_popcount(mask);
 for(int m=1;m<(1<<g.n);m++)if((m&mask)==m){
  bool ok=1;for(int i=0;i<g.n&&ok;i++)if(m>>i&1)for(int j=i+1;j<g.n;j++)if((m>>j&1)&&!(g.a[i]>>j&1))ok=false;
  if(ok)cl.push_back(m);
 }
 function<bool(int,int)> rec=[&](int left,int used){
  if(used==k)return left==0;
  if(!left)return false;
  int rem=__builtin_popcount(left);
  if(rem<k-used)return false;
  int v=__builtin_ctz(left);
  for(int m:cl)if((m>>v&1)&&(m&left)==m){if(rec(left&~m,used+1))return true;}
  return false;
 };
 return rec(mask,0);
}
int main(){
 string s;long long total=0,c5ok=0,no4=0,crit=0;
 while(cin>>s){auto g=decodeg(s);total++;
  if(!coverk(g,(1<<g.n)-1,5))continue;c5ok++;
  if(coverk(g,(1<<g.n)-1,4))continue;no4++;
  bool ok=1;for(int x=0;x<g.n;x++)if(!coverk(g,((1<<g.n)-1)&~(1<<x),4)){ok=0;break;}
  if(ok){crit++;cout<<s<<"\n";}
 }
 cerr<<"total "<<total<<" cover5 "<<c5ok<<" no4 "<<no4<<" crit "<<crit<<"\n";
}
