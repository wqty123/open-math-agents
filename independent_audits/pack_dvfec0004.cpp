#include <bits/stdc++.h>
using namespace std;
struct Edge{uint32_t parent,child;uint16_t tm;uint8_t type;uint64_t perm;};
static void put24(ofstream&out,uint32_t x){unsigned char b[3]={(unsigned char)x,(unsigned char)(x>>8),(unsigned char)(x>>16)};out.write((char*)b,3);}
static void put56(ofstream&out,uint64_t x){unsigned char b[7];for(int i=0;i<7;i++)b[i]=(unsigned char)(x>>(8*i));out.write((char*)b,7);}
int main(){
 ifstream in("/tmp/dvfec_wsdisc_edges.bin",ios::binary);in.seekg(0,ios::end);size_t sz=in.tellg();in.seekg(0);vector<Edge> es(sz/sizeof(Edge));in.read((char*)es.data(),sz);
 uint64_t id=0;for(int x=0;x<13;x++)id|=(uint64_t)x<<(4*x);
 array<uint32_t,12> lc={1,3,12,60,285,1606,8666,52828,263034,552113,3647787,2729981};
 ofstream out("/tmp/dvfec0004.bin",ios::binary);out.write("DVFC0004",8);uint32_t ns=7256376,ne=es.size();out.write((char*)&ns,4);out.write((char*)&ne,4);out.write((char*)lc.data(),48);
 uint32_t nextdef=1;unsigned long long cnt[3]={};
 for(auto&e:es){
  if(e.type==0){
   if(e.child!=nextdef){cerr<<"definition sequence mismatch\n";return 1;}unsigned char t=0;out.write((char*)&t,1);nextdef++;cnt[0]++;
  }else{
   unsigned char t=(e.perm==id)?1:2;out.write((char*)&t,1);put24(out,e.child);if(t==2)put56(out,e.perm);cnt[t]++;
  }
 }
 cerr<<"packed states "<<ns<<" edges "<<ne<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" nextdef "<<nextdef<<"\n";
 cout<<"packed states "<<ns<<" edges "<<ne<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" nextdef "<<nextdef<<"\n";
}
