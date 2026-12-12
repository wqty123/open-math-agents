#include <bits/stdc++.h>
using namespace std;
struct L{int mask,sz,cost,w;uint64_t pairs;};
vector<L> ls;
unsigned long long validct=0;vector<vector<int>> hits;
void rec(int start,int n,int cost,int weight,uint64_t used,vector<int>& cur){
 if(weight==757){hits.push_back(cur);return;}
 if(weight>757||cost>23||n>=11)return;
 for(int i=start;i<(int)ls.size();i++){
  auto &l=ls[i];
  if(weight+l.w>757)break;
  if(cost+l.cost>23)continue;
  if(used&l.pairs)continue;
  cur.push_back(i);rec(i+1,n+1,cost+l.cost,weight+l.w,used|l.pairs,cur);cur.pop_back();
 }
}
int main(){
 vector<int> masks;
 for(int sz=3;sz<=5;sz++)for(int m=0;m<(1<<10);m++)if(__builtin_popcount((unsigned)m)==sz)masks.push_back(m);
 for(int m:masks){vector<int> vs;for(int v=0;v<10;v++)if(m>>v&1)vs.push_back(v);int w=0;uint64_t pr=0;for(int a=0;a<(int)vs.size();a++){w+=1<<vs[a];for(int b=a+1;b<(int)vs.size();b++)pr|=1ULL<<(vs[a]*10+vs[b]);}int sz=vs.size();ls.push_back({m,sz,sz*(sz-1)/2-1,w,pr});}
 sort(ls.begin(),ls.end(),[](auto&a,auto&b){return tie(a.w,a.mask)<tie(b.w,b.mask);});
 vector<int> cur;rec(0,0,0,0,0,cur);
 // all candidates on 13 vertices
 vector<int> cand[6];int cst[6]={0};cst[3]=2;cst[4]=5;cst[5]=9;
 for(int sz=3;sz<=5;sz++)for(int m=0;m<(1<<13);m++)if(__builtin_popcount((unsigned)m)==sz)cand[sz].push_back(m);
 map<int,int> byn,bycost;unsigned long long outsum=0;int maxout=0;int nonzero=0;
 for(auto &h:hits){
  vector<int> rows;int cost=0;for(int i:h){rows.push_back(ls[i].mask);cost+=ls[i].cost;}
  byn[h.size()]++;bycost[cost]++;
  int out=0;
  for(int sz=3;sz<=5;sz++)for(int tm:cand[sz]){
   if(cost+cst[sz]>23)continue;
   bool dup=false,bad=false;int maxsz=0;for(int mm:rows){if(mm==tm)dup=true;if(__builtin_popcount((unsigned)(tm&mm))>1)bad=true;maxsz=max(maxsz,(int)__builtin_popcount((unsigned)mm));}
   if(dup||bad||sz<maxsz)continue;
   if(sz==maxsz){
    int candic=0,maxic=0;
    for(int mm:rows){bool inter=(tm&mm)!=0;if(inter)candic++;if(__builtin_popcount((unsigned)mm)==sz){int ic=0;for(int nn:rows)if(nn!=mm&&(nn&mm))ic++;if(inter)ic++;maxic=max(maxic,ic);}}
    if(candic<maxic)continue;
   }
   out++;
  }
  outsum+=out;maxout=max(maxout,out);if(out)nonzero++;
 }
 cerr<<"hits "<<hits.size()<<" outsum "<<outsum<<" nonzero "<<nonzero<<" maxout "<<maxout<<"\n";
 cerr<<"byn";for(auto z:byn)cerr<<" "<<z.first<<":"<<z.second;cerr<<"\n";
 cerr<<"bycost";for(auto z:bycost)cerr<<" "<<z.first<<":"<<z.second;cerr<<"\n";
}
