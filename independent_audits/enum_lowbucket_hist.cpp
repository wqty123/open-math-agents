#include <bits/stdc++.h>
using namespace std;
struct L{int mask,sz,cost,w;uint64_t pairs;};
vector<L> ls;unsigned long long nodes=0,total=0;
array<uint32_t,1024> freq{},outn{},maxn{},maxcost{},mincost{};
void rec(int start,int n,int cost,int weight,uint64_t used){
 nodes++;
 if(n>0){
  total++;freq[weight]++;outn[weight]+=n;maxn[weight]=max<uint32_t>(maxn[weight],n);maxcost[weight]=max<uint32_t>(maxcost[weight],cost);mincost[weight]=mincost[weight]?min<uint32_t>(mincost[weight],cost):cost;
 }
 if(cost>23||n>=11)return;
 for(int i=start;i<(int)ls.size();i++){
  auto &l=ls[i];
  if(weight+l.w>=1024)break;
  if(cost+l.cost>23)continue;
  if(used&l.pairs)continue;
  rec(i+1,n+1,cost+l.cost,weight+l.w,used|l.pairs);
  if(nodes>1000000000ULL){cerr<<"cap\n";exit(2);}
 }
}
int main(){
 vector<int> masks;
 for(int sz=3;sz<=5;sz++)for(int m=0;m<(1<<10);m++)if(__builtin_popcount((unsigned)m)==sz)masks.push_back(m);
 for(int m:masks){vector<int> vs;for(int v=0;v<10;v++)if(m>>v&1)vs.push_back(v);int w=0;uint64_t pr=0;for(int a=0;a<(int)vs.size();a++){w+=1<<vs[a];for(int b=a+1;b<(int)vs.size();b++)pr|=1ULL<<(vs[a]*10+vs[b]);}int sz=vs.size();ls.push_back({m,sz,sz*(sz-1)/2-1,w,pr});}
 sort(ls.begin(),ls.end(),[](auto&a,auto&b){return tie(a.w,a.mask)<tie(b.w,b.mask);});
 rec(0,0,0,0,0);
 cerr<<"nodes "<<nodes<<" total nonzero families weight<1024 "<<total<<"\n";
 vector<tuple<uint32_t,uint32_t,uint32_t,uint32_t,int>> v;
 for(int w=1;w<1024;w++)if(freq[w])v.push_back({freq[w],outn[w],maxcost[w],mincost[w],w});
 sort(v.begin(),v.end());
 cerr<<"smallest exact low buckets freq,sumlinecount,maxcost,mincost,code\n";
 for(int i=0;i<80&&i<(int)v.size();i++)cerr<<get<0>(v[i])<<","<<get<1>(v[i])<<","<<get<2>(v[i])<<","<<get<3>(v[i])<<","<<get<4>(v[i])<<"\n";
 cerr<<"code757 freq "<<freq[757]<<" sumn "<<outn[757]<<"\n";
}
