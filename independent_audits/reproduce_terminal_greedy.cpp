#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
static const int PT[20][13] = {
{0,1,2,3,4,5,6,7,8,9,10,11,12},
{1,10,9,5,11,2,3,7,8,4,0,12,6},
{9,0,3,12,6,5,7,10,1,11,4,2,8},
{0,9,4,8,6,3,2,12,7,5,10,1,11},
{10,1,2,6,3,5,12,9,11,0,4,8,7},
{10,2,0,7,4,6,9,8,11,1,12,3,5},
{9,6,3,2,10,0,12,11,4,1,7,8,5},
{1,6,5,2,3,10,0,7,4,11,8,9,12},
{6,9,7,1,5,8,10,12,0,11,3,2,4},
{0,9,2,3,5,12,7,4,10,6,8,11,1},
{8,6,11,2,3,0,4,9,1,5,10,12,7},
{7,10,12,8,2,9,6,5,3,1,4,11,0},
{11,10,4,5,7,6,9,1,8,0,3,2,12},
{6,2,4,7,8,12,11,3,10,9,0,1,5},
{7,3,5,2,9,12,11,4,1,6,8,0,10},
{10,6,4,12,9,3,5,1,11,7,8,0,2},
{12,5,8,4,7,1,6,11,0,3,10,2,9},
{1,9,12,8,3,11,5,4,6,7,0,2,10},
{8,9,12,2,3,6,10,4,0,5,1,11,7},
{1,8,7,0,6,11,3,4,2,12,9,5,10}};
inline int pc(unsigned x){return __builtin_popcount(x);}
inline int applyPerm(const int*p,int mask){int out=0;for(int v=0;v<13;v++)if(mask&(1<<v))out|=1<<p[v];return out;}
inline bool covers(int b,int p){return (b&p)==p;}
struct GreedyResult{bool ok;int colors[89];int nobj;};

GreedyResult greedyOne(const int*p,const vector<int>&lines){
 int K=lines.size();vector<int> pl(K);for(int i=0;i<K;i++)pl[i]=applyPerm(p,lines[i]);
 int bigc[11];int nb=0;bool bad=false;
 // bigAssignGo appends new pairs at front then reverses: equivalent sequential original order
 for(int i=0;i<K;i++){
   int forb=0;
   for(int j=0;j<i;j++)if(pl[i]&pl[j])forb|=1<<bigc[j];
   int c=-1;for(int z=0;z<7;z++)if(!(forb&(1<<z))){c=z;break;}
   if(c<0){bad=true;break;}bigc[i]=c;
 }
 if(bad)return {false,{},0};
 // pairAssign permuted
 int used[13]={};int pcv[78];int pmv[78];int np=0;
 for(int u=0;u<13;u++)for(int v=u+1;v<13;v++){
   int pm=(1<<u)|(1<<v);bool cov=false;for(int i=0;i<K;i++)if(covers(pl[i],pm)){cov=true;break;}
   if(cov)continue;
   int forb=used[u]|used[v];
   for(int i=0;i<K;i++)if((pl[i]&(1<<u))||(pl[i]&(1<<v)))forb|=1<<bigc[i];
   int c=-1;for(int z=0;z<13;z++)if(!(forb&(1<<z))){c=z;break;}
   if(c<0)return {false,{},0};
   used[u]|=1<<c;used[v]|=1<<c;pmv[np]=pm;pcv[np]=c;np++;
 }
 // original implicit pairs in lex order, look up permuted pair color
 GreedyResult r{};r.ok=true;r.nobj=0;
 for(int i=0;i<K;i++)r.colors[r.nobj++]=bigc[i];
 for(int u=0;u<13;u++)for(int v=u+1;v<13;v++){
   int pm=(1<<u)|(1<<v);bool cov=false;for(int i=0;i<K;i++)if(covers(lines[i],pm)){cov=true;break;}
   if(cov)continue;
   int qm=applyPerm(p,pm);int c=-1;for(int j=0;j<np;j++)if(pmv[j]==qm){c=pcv[j];break;}
   if(c<0)return {false,{},0};
   r.colors[r.nobj++]=c;
 }
 // validate original complete blocks pairwise properness
 int objs[89];int no=0;for(int x:lines)objs[no++]=x;
 for(int u=0;u<13;u++)for(int v=u+1;v<13;v++){int pm=(1<<u)|(1<<v);bool cov=false;for(int x:lines)if(covers(x,pm)){cov=true;break;}if(!cov)objs[no++]=pm;}
 if(no!=r.nobj)return {false,{},0};
 for(int i=0;i<no;i++){if(r.colors[i]>=13)return {false,{},0};for(int j=i+1;j<no;j++)if((objs[i]&objs[j])&&r.colors[i]==r.colors[j])return {false,{},0};}
 return r;
}
int main(){
 ifstream f("/tmp/sicm0001_edges.bin",ios::binary);vector<unsigned char>d((istreambuf_iterator<char>(f)),{});size_t n=d.size()/24;
 vector<array<uint16_t,11>> rep(7256376);vector<uint8_t> len(7256376);
 for(size_t k=0;k<n;k++){auto q=d.data()+24*k;uint32_t pid,cid;memcpy(&pid,q,4);memcpy(&cid,q+4,4);uint16_t cand;memcpy(&cand,q+8,2);if(q[10]==0){vector<uint16_t> rows;for(int i=0;i<len[pid];i++)rows.push_back(rep[pid][i]);rows.push_back(cand);sort(rows.begin(),rows.end());len[cid]=rows.size();for(int i=0;i<len[cid];i++)rep[cid][i]=rows[i];}}
 vector<uint32_t> states;for(uint32_t s=0;s<rep.size();s++){int K=len[s];if(K<6||K>11)continue;int supp=0;for(int i=0;i<K;i++)supp|=rep[s][i];if(pc(supp)>=12)states.push_back(s);}
 cerr<<"finalstates "<<states.size()<<"\n";
 vector<unsigned char> firstpi(states.size(),255);
 #pragma omp parallel for schedule(dynamic,256)
 for(size_t ii=0;ii<states.size();ii++){
   auto s=states[ii];vector<int> lines;for(int i=0;i<len[s];i++)lines.push_back(rep[s][i]);
   for(int pi=0;pi<20;pi++){auto r=greedyOne(PT[pi],lines);if(r.ok){firstpi[ii]=pi;break;}}
 }
 array<uint64_t,21> hist{};uint64_t hard=0,first3=0,all20=0;for(auto x:firstpi){if(x==255){hist[20]++;hard++;}else{hist[x]++;all20++;if(x<3)first3++;}}
 cout<<"final "<<states.size()<<" first3 "<<first3<<" all20 "<<all20<<" hard "<<hard<<"\n";
 for(int i=0;i<20;i++)cout<<"pi"<<i<<" "<<hist[i]<<"\n";
 ofstream out("/tmp/terminal_hard319_ids.bin",ios::binary);uint32_t magic=0x48313954;out.write((char*)&magic,4);for(size_t i=0;i<states.size();i++)if(firstpi[i]==255){uint32_t s=states[i];out.write((char*)&s,4);}
 cerr<<"hardfile written\n";
}
