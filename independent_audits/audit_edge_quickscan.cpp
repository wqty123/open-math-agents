#include <bits/stdc++.h>
using namespace std;using u32=uint32_t;using u16=uint16_t;using u64=uint64_t;
static int pc(unsigned x){return __builtin_popcount(x);}static int cost(int s){return s==3?2:s==4?5:9;}
int main(){
 ifstream ef("/tmp/e19scanprod/sicm0001_edges_v1.bin",ios::binary);ef.seekg(20);u32 ne;ef.read((char*)&ne,4);ef.seekg(96);struct E{u32 p,c;u16 ca;uint8_t t;u64 pm;};vector<E> es(ne);for(u32 z=0;z<ne;z++){unsigned char r[24];ef.read((char*)r,24);memcpy(&es[z].p,r,4);memcpy(&es[z].c,r+4,4);memcpy(&es[z].ca,r+8,2);es[z].t=r[10];memcpy(&es[z].pm,r+16,8);}
 vector<vector<u16>> rows(7256376);rows[0]={};for(auto&e:es)if(e.t==0){auto x=rows[e.p];x.push_back(e.ca);sort(x.begin(),x.end());rows[e.c]=x;}
 u64 bad=0,badi=0,goodi=0;array<u64,3> badt{};
 for(auto&e:es){auto&bs=rows[e.p];u16 b=e.ca;bool legal=pc(b)>=3&&pc(b)<=5;int cl=0;for(auto u:bs){cl+=cost(pc(u));if(pc(u&b)>1)legal=false;}legal=legal&&cl+cost(pc(b))<=23;bool size=true;for(auto u:bs)if(pc(u)>pc(b))size=false;
  auto ic=[&](u16 x){int z=0;for(auto u:bs)if(u!=x&&(u&x))z++;return z;};
  bool tied=true;for(auto u:bs)if(pc(u)==pc(b)){int lhs=ic(u)+((u&b)?1:0),rhs=ic(b);if(lhs>rhs)tied=false;}
  bool qs=legal&&size&&tied;if(!qs){bad++;badt[e.t]++;if(cl+cost(pc(b))<=21)badi++;if(bad<5)cerr<<"bad p"<<e.p<<" ca"<<b<<" t"<<(int)e.t<<" legal"<<legal<<" size"<<size<<" tied"<<tied<<" cost"<<cl+cost(pc(b))<<"\n";}else if(cl+cost(pc(b))<=21)goodi++;
 }
 cerr<<"quickscan bad "<<bad<<" bytype "<<badt[0]<<","<<badt[1]<<","<<badt[2]<<" badInternal "<<badi<<" goodInternal "<<goodi<<"\n";
}
