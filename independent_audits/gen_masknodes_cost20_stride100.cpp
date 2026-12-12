#include <bits/stdc++.h>
using namespace std;
struct Row{uint32_t pi;uint8_t cost,msz,lev;uint16_t ms[11];};
int main(){
 ifstream rin("/tmp/sipp0001_rows.bin",ios::binary);rin.seekg(64);
 unordered_map<uint32_t,array<uint16_t,11>> mm;unordered_map<uint32_t,int> lev;
 while(true){char r[48];rin.read(r,48);if(!rin)break;uint32_t pi;memcpy(&pi,r,4);if(mm.count(pi))continue;array<uint16_t,11>a{};for(int i=0;i<11;i++)memcpy(&a[i],r+8+2*i,2);mm[pi]=a;lev[pi]=r[6];}
 ifstream in("/tmp/sicm0001_edges.bin",ios::binary);in.seekg(0,ios::end);size_t sz=in.tellg();in.seekg(0);size_t n=sz/24;
 vector<uint32_t> cnt(7256376,0);vector<char> has(7256376,0);
 for(size_t z=0;z<n;z++){char r[24];in.read(r,24);uint32_t p;memcpy(&p,r,4);cnt[p]++;has[p]=1;}
 vector<uint32_t> allp;for(uint32_t i=0;i<has.size();i++)if(has[i]&&lev[i]==10)allp.push_back(i);vector<uint32_t> ps;for(int z=0;z<100&&z<(int)allp.size();z++)ps.push_back(allp[(size_t)z*(allp.size()-1)/99]);
 unordered_set<uint32_t> sel(ps.begin(),ps.end());
 vector<vector<array<uint64_t,4>>> edges(7256376);in.clear();in.seekg(0);
 uint64_t id=0;for(int x=0;x<13;x++)id|=(uint64_t)x<<(4*x);
 for(size_t z=0;z<n;z++){char r[24];in.read(r,24);uint32_t p,ch;uint16_t tm;uint8_t typ;uint64_t perm;memcpy(&p,r,4);memcpy(&ch,r+4,4);memcpy(&tm,r+8,2);typ=r[10];memcpy(&perm,r+16,8);if(sel.count(p)){uint64_t st=typ==0?0:(perm==id?1:2);edges[p].push_back({tm,ch,st,perm});}}
 ofstream out("/tmp/sicm_masknodes_cost20_stride100.csv");out<<"kind,state,level,masks,cand,child,streamtype,perm52hex\n";
 for(uint32_t p:ps){
   out<<"node,"<<p<<","<<lev[p]<<",\"";for(int i=0;i<lev[p];i++){if(i)out<<" ";out<<hex<<mm[p][i]<<dec;}out<<"\",,,,\n";
   for(auto e:edges[p])out<<"edge,"<<p<<",,,"<<e[0]<<","<<e[1]<<","<<e[2]<<","<<hex<<e[3]<<dec<<"\n";
 }
 cerr<<"wrote nodes "<<ps.size()<<" edges ";size_t ne=0;for(auto p:ps)ne+=edges[p].size();cerr<<ne<<" first "<<ps.front()<<" last "<<ps.back()<<"\n";
}
