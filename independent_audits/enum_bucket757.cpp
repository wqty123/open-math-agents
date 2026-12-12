#include <bits/stdc++.h>
using namespace std;
struct L{int mask,sz,cost,w;uint64_t pairs;};
vector<L> ls;
struct Rec{int n;uint64_t usedpairs;};
unsigned long long nodes=0,validct=0;vector<vector<int>> hits;
void rec(int start,int n,int cost,int weight,uint64_t used,vector<int>& cur){
 nodes++;
 if(weight==757){
  validct++;hits.push_back(cur);
  // cannot add positive weight, so no need continue if exact, but adding impossible positive => return
  return;
 }
 if(weight>757||cost>23||n>=11)return;
 // remaining possible lines must add positive min weight; simple bound
 for(int i=start;i<(int)ls.size();i++){
  auto &l=ls[i];
  if(weight+l.w>757) break; // sorted by weight then mask? only valid if sorted weight ascending globally
  if(cost+l.cost>23)continue;
  if(used&l.pairs)continue;
  cur.push_back(i);
  rec(i+1,n+1,cost+l.cost,weight+l.w,used|l.pairs,cur);
  cur.pop_back();
  if(nodes>5000000000ULL){cerr<<"node cap\n";exit(2);}
 }
}
int main(){
 vector<int> masks;
 for(int sz=3;sz<=5;sz++)for(int m=0;m<(1<<10);m++)if(__builtin_popcount((unsigned)m)==sz)masks.push_back(m);
 sort(masks.begin(),masks.end());
 for(int m:masks){
  vector<int> vs;for(int v=0;v<10;v++)if(m>>v&1)vs.push_back(v);
  int w=0;uint64_t pr=0;for(int a=0;a<(int)vs.size();a++){w+=1<<vs[a];for(int b=a+1;b<(int)vs.size();b++)pr|=1ULL<<(vs[a]*10+vs[b]);}
  int sz=vs.size();ls.push_back({m,sz,sz*(sz-1)/2-1,w,pr});
 }
 sort(ls.begin(),ls.end(),[](auto&a,auto&b){return tie(a.w,a.mask)<tie(b.w,b.mask);});
 vector<int> cur;rec(0,0,0,0,0,cur);
 cerr<<"lines "<<ls.size()<<" nodes "<<nodes<<" hits "<<validct<<"\n";
 for(auto &h:hits){
  cerr<<"hit n"<<h.size()<<" rows";int um=0,cost=0;
  for(int i:h){cerr<<" "<<ls[i].mask;um|=ls[i].mask;cost+=ls[i].cost;}
  cerr<<" supp"<<__builtin_popcount((unsigned)um)<<" cost"<<cost<<"\\n";
 }
}
