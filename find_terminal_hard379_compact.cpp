#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
static const int PT[20][13] = {
{0,1,2,3,4,5,6,7,8,9,10,11,12},{1,10,9,5,11,2,3,7,8,4,0,12,6},{9,0,3,12,6,5,7,10,1,11,4,2,8},{0,9,4,8,6,3,2,12,7,5,10,1,11},{10,1,2,6,3,5,12,9,11,0,4,8,7},{10,2,0,7,4,6,9,8,11,1,12,3,5},{9,6,3,2,10,0,12,11,4,1,7,8,5},{1,6,5,2,3,10,0,7,4,11,8,9,12},{6,9,7,1,5,8,10,12,0,11,3,2,4},{0,9,2,3,5,12,7,4,10,6,8,11,1},{8,6,11,2,3,0,4,9,1,5,10,12,7},{7,10,12,8,2,9,6,5,3,1,4,11,0},{11,10,4,5,7,6,9,1,8,0,3,2,12},{6,2,4,7,8,12,11,3,10,9,0,1,5},{7,3,5,2,9,12,11,4,1,6,8,0,10},{10,6,4,12,9,3,5,1,11,7,8,0,2},{12,5,8,4,7,1,6,11,0,3,10,2,9},{1,9,12,8,3,11,5,4,6,7,0,2,10},{8,9,12,2,3,6,10,4,0,5,1,11,7},{1,8,7,0,6,11,3,4,2,12,9,5,10}};
inline int pc(unsigned x){return __builtin_popcount(x);}
inline int szcost(int s){return s==3?2:s==4?5:9;}
inline int applyPerm(const int*p,int mask){int out=0;for(int v=0;v<13;v++)if(mask&(1<<v))out|=1<<p[v];return out;}
inline bool covers(int b,int p){return (b&p)==p;}
bool verifyGreedy(const vector<int>&lines,int pi){
 const int*p=PT[pi];int K=lines.size();vector<int> pl(K);for(int i=0;i<K;i++)pl[i]=applyPerm(p,lines[i]);
 int bigc[11];
 for(int i=0;i<K;i++){int forb=0;for(int j=0;j<i;j++)if(pl[i]&pl[j])forb|=1<<bigc[j];int c=-1;for(int z=0;z<7;z++)if(!(forb&(1<<z))){c=z;break;}if(c<0)return false;bigc[i]=c;}
 int used[13]={};int pcv[78],pmv[78],np=0;
 for(int u=0;u<13;u++)for(int v=u+1;v<13;v++){
  int pm=(1<<u)|(1<<v);bool cov=false;for(int i=0;i<K;i++)if(covers(pl[i],pm)){cov=true;break;}if(cov)continue;
  int forb=used[u]|used[v];for(int i=0;i<K;i++)if((pl[i]&(1<<u))||(pl[i]&(1<<v)))forb|=1<<bigc[i];
  int c=-1;for(int z=0;z<13;z++)if(!(forb&(1<<z))){c=z;break;}if(c<0)return false;
  used[u]|=1<<c;used[v]|=1<<c;pmv[np]=pm;pcv[np]=c;np++;
 }
 vector<int> colors;colors.reserve(89);for(int i=0;i<K;i++)colors.push_back(bigc[i]);
 for(int u=0;u<13;u++)for(int v=u+1;v<13;v++){
  int pm=(1<<u)|(1<<v);bool cov=false;for(int i=0;i<K;i++)if(covers(lines[i],pm)){cov=true;break;}if(cov)continue;
  int qm=applyPerm(p,pm),c=-1;for(int j=0;j<np;j++)if(pmv[j]==qm){c=pcv[j];break;}if(c<0)return false;colors.push_back(c);
 }
 vector<int> objs;objs.reserve(89);for(int x:lines)objs.push_back(x);
 for(int u=0;u<13;u++)for(int v=u+1;v<13;v++){int pm=(1<<u)|(1<<v);bool cov=false;for(int x:lines)if(covers(x,pm)){cov=true;break;}if(!cov)objs.push_back(pm);}
 if((int)objs.size()!=(int)colors.size())return false;
 for(int i=0;i<(int)objs.size();i++){if(colors[i]>=13)return false;for(int j=i+1;j<(int)objs.size();j++)if((objs[i]&objs[j])&&colors[i]==colors[j])return false;}
 return true;
}

struct TR{uint32_t si;uint16_t cand;uint8_t k;array<uint16_t,11> rows;};
inline bool passSI(const vector<uint16_t>&lines,uint16_t x){
 int xs=pc(x);
 for(int m:lines)if(pc(m)>xs)return false;
 int cx=0;for(int m:lines)if(m&x)cx++;
 for(int m:lines){
  if(pc(m)!=xs)continue;
  int cm=0;for(int q:lines)if(q!=m&&(q&m))cm++;
  int add=(m&x)?1:0;
  if(!(cx>=cm+add))return false;
 }
 return true;
}
int main(){
 ifstream in("/tmp/dvfec_sizeinter.bin",ios::binary);char magic[9];in.read(magic,9);if(string(magic,9)!="DVFECSI01"){cerr<<"bad magic\n";return 1;}
 vector<pair<int,int>> candbase[6];
 for(int sz=3;sz<=5;sz++){function<void(int,int,int)> rec=[&](int start,int left,int mask){if(!left){candbase[sz].push_back({mask,szcost(sz)});return;}for(int v=start;v<=13-left;v++)rec(v+1,left-1,mask|(1<<v));};rec(0,sz,0);}
 vector<vector<uint16_t>> states(1);vector<int> levelStart(14),levelCount(14);levelCount[0]=1;uint64_t trans=0;
 vector<TR> trs;trs.reserve(10300000);
 for(int k=0;k<12;k++){
  int ls=levelStart[k],lc=levelCount[k],ns=states.size(),nc=0;
  for(int si=ls;si<ls+lc;si++){
   auto lines=states[si];int cost=0;for(int m:lines)cost+=szcost(pc(m));
   if(k<11)for(int sz=3;sz<=5;sz++){
    int csz=szcost(sz);if(cost+csz>23)continue;
    for(auto [tm,cc]:candbase[sz]){
     bool legal=true;for(int m:lines)if(pc(tm&m)>1){legal=false;break;}
     if(!legal||!passSI(lines,(uint16_t)tm))continue;
     unsigned char typ;in.read((char*)&typ,1);trans++;
     vector<uint16_t> base=lines;base.push_back(tm);sort(base.begin(),base.end());
     int tc=cost+csz;
     if(tc>=22){TR r{};r.si=si;r.cand=tm;r.k=base.size();copy(base.begin(),base.end(),r.rows.begin());trs.push_back(r);}
     if(typ==0){states.push_back(base);nc++;}
     else{uint32_t ci;uint64_t packed;in.read((char*)&ci,4);in.read((char*)&packed,8);}
    }
   }
  }
  levelStart[k+1]=ns;levelCount[k+1]=nc;
 }
 cerr<<"states "<<states.size()<<" trans "<<trans<<" termedges "<<trs.size()<<" streampos "<<in.tellg()<<"\n";
 vector<int> first(trs.size(),-1);array<long long,20> hist{};
 #pragma omp parallel for schedule(dynamic,256)
 for(long long ii=0;ii<(long long)trs.size();ii++){auto &r=trs[ii];vector<int> lines;for(int i=0;i<r.k;i++)lines.push_back(r.rows[i]);for(int pi=0;pi<20;pi++)if(verifyGreedy(lines,pi)){first[ii]=pi;break;}}
 ofstream hard("/tmp/dvfec_terminal_edge_hard.txt");long long hit=0,miss=0;
 for(size_t i=0;i<trs.size();i++){if(first[i]>=0){hit++;hist[first[i]]++;}else{miss++;hard<<trs[i].si<<" "<<trs[i].cand;for(int j=0;j<trs[i].k;j++)hard<<" "<<trs[i].rows[j];hard<<"\n";}}
 cout<<"termedges "<<trs.size()<<" hit "<<hit<<" miss "<<miss<<" dist";for(int i=0;i<20;i++)if(hist[i])cout<<" "<<i<<":"<<hist[i];cout<<"\n";
 return miss==379?0:1;
}
