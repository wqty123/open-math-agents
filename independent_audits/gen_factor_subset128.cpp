#include <bits/stdc++.h>
using namespace std;
int pc13(int x){return __builtin_popcount(x);}
using u128=__uint128_t;
int main(){
 vector<pair<int,int>> ep; vector<int> ei(169,-1);
 for(int j=0;j<13;j++)for(int i=0;i<j;i++){ei[i*13+j]=ep.size();ep.push_back({i,j});}
 int F[13]={0}; // bit positions 0..77 fit in int64 but return int impossible >32
 u128 FF[13]={0};
 for(int r=0;r<13;r++)for(int z=1;z<=6;z++){
  int a=(r+z)%13,b=(r+13-z)%13;if(a>b)swap(a,b);FF[r]|=((u128)1)<<ei[a*13+b];
 }
 string line; long rows=0,solved=0,fail=0; vector<int> hist(14,0); double sumnodes=0; int maxnodes=0;
 while(getline(cin,line)){
  if(line.empty())continue;rows++;
  stringstream ss(line);int m;string suph;ss>>m>>suph;vector<int> ms(m);for(auto &x:ms)ss>>x;string bar;ss>>bar;vector<int> lc(m);for(auto &x:lc)ss>>x;
  u128 cov=0;int pd[13]={0};
  for(int x:ms){vector<int> vs;for(int v=0;v<13;v++)if(x>>v&1)vs.push_back(v);for(int a=0;a<(int)vs.size();a++)for(int b=a+1;b<(int)vs.size();b++)cov|=((u128)1)<<ei[vs[a]*13+vs[b]];}
  u128 uncov=~cov;
  // actually bits only canonical pair positions; high unused bits beyond 77 irrelevant. clear non-pair positions not needed because factor masks only pair positions.
  u128 avoid[5]={0}; unsigned long long lowdegPacked[5][13];
  for(int c=0;c<5;c++){
   int sup=0;for(int z=0;z<m;z++)if(lc[z]==c)sup|=ms[z];
   u128 av=0;
   for(int e=0;e<78;e++){auto [i,j]=ep[e];if(!((sup>>i)&1)&&!((sup>>j)&1))av|=((u128)1)<<e;}
   avoid[c]=av;
   for(int f=0;f<13;f++){
    u128 sel=uncov&av&FF[f];unsigned long long pk=0;
    for(int v=0;v<13;v++){
     int cnt=0;
     for(int e=0;e<78;e++)if(((sel>>e)&1)&&(ep[e].first==v||ep[e].second==v))cnt++;
     pk |= (unsigned long long)cnt<<(4*v);
    }
    lowdegPacked[c][f]=pk;
   }
  }
  unsigned long long pdp=0;
  for(int v=0;v<13;v++){
   int cnt=0;for(int e=0;e<78;e++)if(((uncov>>e)&1)&&(ep[e].first==v||ep[e].second==v))cnt++;
   pdp|=(unsigned long long)cnt<<(4*v);
  }
  int found=-1,nodes=0;
  // iterate 5-subsets
  for(int a=0;a<13&&found<0;a++)for(int b=a+1;b<13&&found<0;b++)for(int c=b+1;c<13&&found<0;c++)for(int d=c+1;d<13&&found<0;d++)for(int e=d+1;e<13&&found<0;e++){
   nodes++;
   int fs[5]={a,b,c,d,e};unsigned long long lp=0;
   // assign sorted factors respectively to colors0..4: color labels freely permutable
   for(int z=0;z<5;z++)lp += lowdegPacked[z][fs[z]];
   bool ok=true;int crit=0;
   for(int v=0;v<13;v++){
    int p=(pdp>>(4*v))&15,l=(lp>>(4*v))&15,r=p-l;
    if(r<0||r>8){ok=false;break;}
    if(r==8)crit|=1<<v;
   }
   if(!ok)continue;
   int cn=__builtin_popcount(crit);
   if(cn>3)continue;
   if(cn==3){
    int vs[3],q=0;for(int v=0;v<13;v++)if(crit>>v&1)vs[q++]=v;
    auto isedge=[&](int x,int y){if(x>y)swap(x,y);return ((uncov>>ei[x*13+y])&1);};
    int ec=isedge(vs[0],vs[1])+isedge(vs[0],vs[2])+isedge(vs[1],vs[2]);
    if(ec>2)continue;
   }
   found=(a)|(b<<4)|(c<<8)|(d<<12)|(e<<16);
  }
  sumnodes+=nodes;maxnodes=max(maxnodes,nodes);
  if(found>=0){solved++;cout<<rows-1<<" "<<found<<"\n";}else{fail++;if(fail<=5)cerr<<"fail row "<<rows-1<<"\n";}
 }
 cerr<<"rows "<<rows<<" solved "<<solved<<" fail "<<fail<<" avgnodes "<<sumnodes/max(1L,rows)<<" maxnodes "<<maxnodes<<"\n";
}
