#include <bits/stdc++.h>
using namespace std;
struct Edge{uint32_t parent,child;uint16_t tm;uint8_t type;uint64_t perm;};
int main(){
 ifstream in("/tmp/dvfec_disc_edges.bin",ios::binary);in.seekg(0,ios::end);size_t sz=in.tellg();in.seekg(0);vector<Edge> es(sz/sizeof(Edge));in.read((char*)es.data(),sz);
 uint64_t id=0;for(int x=0;x<13;x++)id|=(uint64_t)x<<(4*x);
 // level counts from state catalog; stream order preserves levels nondecreasing by construction
 ifstream bn("/tmp/unified_states_all.bin",ios::binary);vector<char> b((istreambuf_iterator<char>(bn)),{});vector<int> lev;size_t pos=0;while(pos<b.size()){int k=(uint8_t)b[pos++];lev.push_back(k);pos+=2*k;}
 // Since discovery order is a permutation within each level, counts are same as catalog.
 array<uint32_t,12> lc{};for(int x:lev)lc[x]++;
 ofstream out("/tmp/dvfec0003.bin",ios::binary);out.write("DVFC0003",8);uint32_t ns=lev.size(),ne=es.size();out.write((char*)&ns,4);out.write((char*)&ne,4);out.write((char*)lc.data(),48);
 uint32_t nextdef=1;unsigned long long cnt[3]={};
 for(auto&e:es){
  if(e.type==0){
   if(e.child!=nextdef){cerr<<"definition sequence mismatch at "<<nextdef<<" got "<<e.child<<"\n";return 1;}
   unsigned char t=0;out.write((char*)&t,1);nextdef++;cnt[0]++;
  }else{
   unsigned char t=(e.perm==id)?1:2;out.write((char*)&t,1);out.write((char*)&e.child,4);if(t==2)out.write((char*)&e.perm,8);cnt[t]++;
  }
 }
 cerr<<"packed states "<<ns<<" edges "<<ne<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" nextdef "<<nextdef<<"\n";
 cout<<"packed states "<<ns<<" edges "<<ne<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" nextdef "<<nextdef<<"\n";
}
