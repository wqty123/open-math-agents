#include <bits/stdc++.h>
using namespace std;
struct G{int a[11];};
G decodeg(const string&s){G g{};int n=s[0]-63,z=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int bit=(s[1+z/6]-63)>>(5-z%6)&1;z++;if(bit){g.a[i]|=1<<j;g.a[j]|=1<<i;}}return g;}
bool pm(G&g,int mask){
 if(!mask)return true;int v=__builtin_ctz(mask);int rest=mask&~(1<<v),avail=rest&g.a[v];
 while(avail){int b=avail&-avail;avail-=b;if(pm(g,rest&~b))return true;}return false;
}
bool fc(G&g){for(int x=0;x<11;x++)if(!pm(g,((1<<11)-1)&~(1<<x)))return false;return true;}
int main(){
 string s;long long total=0,tri1=0,fcc=0,coverbad=0,good=0;
 while(cin>>s){auto g=decodeg(s);total++;vector<int> tris;int tri=0,tvs=0;
  for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)for(int k=j+1;k<11;k++)if((g.a[i]>>j&1)&&(g.a[i]>>k&1)&&(g.a[j]>>k&1)){tri++;tvs=(1<<i)|(1<<j)|(1<<k);}
  if(tri!=1)continue;tri1++;
  if(!fc(g))continue;fcc++;
  int rem=((1<<11)-1)&~tvs;
  if(pm(g,rem)){coverbad++;continue;}
  good++;cout<<s<<"\n";
 }
 cerr<<"total "<<total<<" tri1 "<<tri1<<" fc "<<fcc<<" coverbad "<<coverbad<<" good "<<good<<"\n";
}
