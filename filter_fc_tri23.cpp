#include <bits/stdc++.h>
using namespace std;
struct G{int a[11];};
G decodeg(const string&s){G g{};int n=s[0]-63,z=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int bit=(s[1+z/6]-63)>>(5-z%6)&1;z++;if(bit){g.a[i]|=1<<j;g.a[j]|=1<<i;}}return g;}
bool pm(G&g,int mask){
 if(!mask)return true;int v=__builtin_ctz(mask);int rest=mask&~(1<<v),avail=rest&g.a[v];
 while(avail){int b=avail&-avail;avail-=b;if(pm(g,rest&~b))return true;}return false;
}
bool fc(G&g){for(int x=0;x<11;x++)if(!pm(g,((1<<11)-1)&~(1<<x)))return false;return true;}
bool cover5(G&g){
 vector<int> cl;
 for(int m=1;m<(1<<11);m++){
  bool ok=1;for(int i=0;i<11&&ok;i++)if(m>>i&1)for(int j=i+1;j<11;j++)if((m>>j&1)&&!(g.a[i]>>j&1))ok=false;
  if(ok)cl.push_back(m);
 }
 for(int x=0;x<5;x++){
  // recursive exact partition into five nonempty cliques; order by first uncovered vertex avoids duplicates
 }
 function<bool(int,int)> rec=[&](int left,int used){
  if(used==5)return left==0;
  if(!left)return false;
  int v=__builtin_ctz(left);
  for(int m:cl)if((m>>v&1)&&(m&left)==m){if(rec(left&~m,used+1))return true;}
  return false;
 };
 return rec((1<<11)-1,0);
}
int main(int argc,char**argv){
 string s;long long tri23=0,fcc=0,coverbad=0,good=0;map<int,long long> goodtri;
 ofstream out2("/tmp/fc_tri2_good.g6"),out3("/tmp/fc_tri3_good.g6");
 while(cin>>s){auto g=decodeg(s);int tri=0;
  for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)for(int k=j+1;k<11;k++)if((g.a[i]>>j&1)&&(g.a[i]>>k&1)&&(g.a[j]>>k&1))tri++;
  if(tri!=2&&tri!=3)continue;tri23++;
  if(!fc(g))continue;fcc++;
  if(cover5(g)){coverbad++;continue;}
  good++;goodtri[tri]++;(tri==2?out2:out3)<<s<<"\n";
 }
 cerr<<"tri23 "<<tri23<<" fc "<<fcc<<" coverbad "<<coverbad<<" good "<<good;for(auto x:goodtri)cerr<<" t"<<x.first<<":"<<x.second;cerr<<"\n";
}
