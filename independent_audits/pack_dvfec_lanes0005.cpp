#include <bits/stdc++.h>
using namespace std;
struct Edge{uint32_t parent,child;uint16_t tm;uint8_t type;uint64_t perm;};
static inline void setbit(vector<unsigned char>&lane,size_t q){lane[q/8]|=1u<<(q%8);}
int main(){
 ifstream in("/tmp/dvfec_cm_edges.bin",ios::binary);in.seekg(0,ios::end);size_t sz=in.tellg();in.seekg(0);vector<Edge> es(sz/sizeof(Edge));in.read((char*)es.data(),sz);
 uint64_t id=0;for(int x=0;x<13;x++)id|=(uint64_t)x<<(4*x);
 size_t E=es.size(),R=0,P=0;for(auto&e:es)if(e.type){R++;if(e.perm!=id)P++;}
 size_t W=(E+4095)/4096*4096,WR=(R+4095)/4096*4096,WP=(P+4095)/4096*4096;
 size_t bytesT=W/8,bytesR=WR/8,bytesP=WP/8;
 vector<unsigned char> t0(bytesT),t1(bytesT);vector<vector<unsigned char>> cl(23,vector<unsigned char>(bytesR)),pl(52,vector<unsigned char>(bytesP));
 size_t rq=0,pq=0;unsigned long long cnt[3]={};
 for(size_t q=0;q<E;q++){
  auto&e=es[q];int typ=e.type==0?0:(e.perm==id?1:2);cnt[typ]++;
  if(typ&1)setbit(t0,q);if(typ&2)setbit(t1,q);
  if(typ){
   for(int z=0;z<23;z++)if((e.child>>z)&1)setbit(cl[z],rq);
   rq++;
   if(typ==2){
    for(int z=0;z<52;z++)if((e.perm>>z)&1)setbit(pl[z],pq);
    pq++;
   }
  }
 }
 ofstream out("/tmp/dvfec_cm0005_lanes.bin",ios::binary);out.write("DVFL0005",8);
 uint32_t vals[8]={(uint32_t)7256376,(uint32_t)E,(uint32_t)R,(uint32_t)P,(uint32_t)W,(uint32_t)WR,(uint32_t)WP,0};
 out.write((char*)vals,32);array<uint32_t,12> lc={1,3,12,60,285,1606,8666,52828,263034,552113,3647787,2729981};out.write((char*)lc.data(),48);
 out.write((char*)t0.data(),t0.size());out.write((char*)t1.data(),t1.size());
 for(auto&x:cl)out.write((char*)x.data(),x.size());
 for(auto&x:pl)out.write((char*)x.data(),x.size());
 cerr<<"lanes edges "<<E<<" R "<<R<<" P "<<P<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" widths "<<W<<","<<WR<<","<<WP<<" size "<<(long long)out.tellp()<<"\n";
}
