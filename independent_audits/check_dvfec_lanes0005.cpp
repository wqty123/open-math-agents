#include <bits/stdc++.h>
using namespace std;
struct Edge{uint32_t parent,child;uint16_t tm;uint8_t type;uint64_t perm;};
static inline bool getbit(const vector<unsigned char>&lane,size_t q){return (lane[q/8]>>(q%8))&1;}
int main(){
 ifstream in("/tmp/dvfec_cm0005_lanes.bin",ios::binary);vector<char> b((istreambuf_iterator<char>(in)),{});if(b.size()<88||memcmp(b.data(),"DVFL0005",8)){cerr<<"bad header\n";return 1;}
 uint32_t ns,E,R,P,W,WR,WP,z;memcpy(&ns,b.data()+8,4);memcpy(&E,b.data()+12,4);memcpy(&R,b.data()+16,4);memcpy(&P,b.data()+20,4);memcpy(&W,b.data()+24,4);memcpy(&WR,b.data()+28,4);memcpy(&WP,b.data()+32,4);
 size_t off=88,bt=W/8,br=WR/8,bp=WP/8;
 vector<unsigned char> t0(b.data()+off,b.data()+off+bt),t1;off+=bt,t1.assign(b.data()+off,b.data()+off+bt);off+=bt;
 vector<vector<unsigned char>> cl(23),pl(52);for(int i=0;i<23;i++){cl[i].assign(b.data()+off,b.data()+off+br);off+=br;}for(int i=0;i<52;i++){pl[i].assign(b.data()+off,b.data()+off+bp);off+=bp;}
 if(off!=b.size()){cerr<<"size mismatch\n";return 1;}
 ifstream ei("/tmp/dvfec_cm_edges.bin",ios::binary);ei.seekg(0,ios::end);size_t sz=ei.tellg();ei.seekg(0);vector<Edge> es(sz/sizeof(Edge));ei.read((char*)es.data(),sz);
 uint64_t id=0;for(int x=0;x<13;x++)id|=(uint64_t)x<<(4*x);size_t rq=0,pq=0;unsigned long long cnt[3]={};
 for(size_t q=0;q<E;q++){
  int typ=(getbit(t0,q)?1:0)|(getbit(t1,q)?2:0);cnt[typ]++;auto&e=es[q];int want=e.type==0?0:(e.perm==id?1:2);
  if(typ!=want){cerr<<"type mismatch "<<q<<"\n";return 1;}
  if(typ){uint32_t ch=0;for(int z=0;z<23;z++)if(getbit(cl[z],rq))ch|=1u<<z;if(ch!=e.child){cerr<<"child mismatch "<<q<<"\n";return 1;}rq++;if(typ==2){uint64_t pm=0;for(int z=0;z<52;z++)if(getbit(pl[z],pq))pm|=1ull<<z;if(pm!=e.perm){cerr<<"perm mismatch "<<q<<"\n";return 1;}pq++;}}
 }
 if(rq!=R||pq!=P){cerr<<"rq/pq mismatch\n";return 1;}
 cerr<<"VALID lanes edges "<<E<<" R "<<R<<" P "<<P<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<"\n";
}
