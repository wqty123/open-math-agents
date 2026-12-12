#include <bits/stdc++.h>
using namespace std;using u32=uint32_t;using u16=uint16_t;using u64=uint64_t;
static int pc(unsigned x){return __builtin_popcount(x);}static int cost(int s){return s==3?2:s==4?5:9;}
struct E{u32 p,c;u16 ca;unsigned char t;u64 pm;};
static bool qsOne(const vector<u16>&bs,int cl,u16 b){
 if(pc(b)<3||pc(b)>5)return false;int cb=cost(pc(b));if(cl+cb>23)return false;
 for(auto u:bs)if(pc(u&b)>1)return false;
 for(auto u:bs)if(pc(u)>pc(b))return false;
 int rhs=0;for(auto u:bs)if(u&b)rhs++;
 for(auto u:bs)if(pc(u)==pc(b)){int lhs=0;for(auto v:bs)if(v!=u&&(v&u))lhs++;if(u&b)lhs++;if(lhs>rhs)return false;}
 return true;
}
int main(){
 ifstream ef("/tmp/e19scanprod/sicm0001_edges_v1.bin",ios::binary);ef.seekg(96);u32 ne=12664768;vector<E> es(ne);for(auto&e:es){unsigned char r[24];ef.read((char*)r,24);memcpy(&e.p,r,4);memcpy(&e.c,r+4,4);memcpy(&e.ca,r+8,2);e.t=r[10];memcpy(&e.pm,r+16,8);}
 vector<vector<u16>> rows(7256376);vector<int> cl(7256376);for(auto&e:es)if(e.t==0){rows[e.c]=rows[e.p];rows[e.c].push_back(e.ca);sort(rows[e.c].begin(),rows[e.c].end());cl[e.c]=cl[e.p]+cost(pc(e.ca));}
 vector<vector<u16>> actual(7256376);for(auto&e:es)if(cl[e.p]+cost(pc(e.ca))<=21)actual[e.p].push_back(e.ca);
 for(auto&v:actual)sort(v.begin(),v.end());
 vector<u16> cand;for(u16 m=0;m<8192;m++)if(pc(m)>=3&&pc(m)<=5)cand.push_back(m);
 cerr<<"candidates "<<cand.size()<<"\n";
 vector<char> bad(7256376);u64 totalExpected=0,totalActual=0,nodes=0;
 #pragma omp parallel for schedule(dynamic,1000) reduction(+:totalExpected,totalActual,nodes)
 for(u32 st=0;st<7256376;st++)if(!actual[st].empty()){
  nodes++;totalActual+=actual[st].size();vector<u16> exp;
  for(u16 m:cand)if(qsOne(rows[st],cl[st],m)&&cl[st]+cost(pc(m))<=21)exp.push_back(m);
  totalExpected+=exp.size();
  if(exp!=actual[st])bad[st]=1;
 }
 int nb=0;u32 ex=0;for(u32 i=0;i<7256376;i++)if(bad[i]){if(!nb)ex=i;nb++;}
 cerr<<"nodes "<<nodes<<" expectedInternal "<<totalExpected<<" actualInternal "<<totalActual<<" mismatchParents "<<nb<<" first "<<ex<<"\n";
 if(nb){auto cmp=[&](u32 st){cerr<<"parent "<<st<<" expected";for(u16 m:cand)if(qsOne(rows[st],cl[st],m)&&cl[st]+cost(pc(m))<=21)cerr<<" "<<m;cerr<<" actual";for(auto x:actual[st])cerr<<" "<<x;cerr<<"\n";};cmp(ex);}
}
