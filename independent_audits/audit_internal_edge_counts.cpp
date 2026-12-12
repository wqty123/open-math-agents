#include <bits/stdc++.h>
using namespace std;using u32=uint32_t;using u16=uint16_t;using u64=uint64_t;
static int pc(unsigned x){return __builtin_popcount(x);}static int cost(int s){return s==3?2:s==4?5:9;}
int main(){
 ifstream ef("/tmp/e19scanprod/sicm0001_edges_v1.bin",ios::binary);ef.seekg(20);u32 ne;ef.read((char*)&ne,4);ef.seekg(96);
 struct E{u32 p,c;u16 ca;uint8_t t;u64 pm;};vector<E> es(ne);for(u32 z=0;z<ne;z++){unsigned char r[24];ef.read((char*)r,24);memcpy(&es[z].p,r,4);memcpy(&es[z].c,r+4,4);memcpy(&es[z].ca,r+8,2);es[z].t=r[10];memcpy(&es[z].pm,r+16,8);}
 vector<vector<u16>> rows(7256376);rows[0]={};for(auto&e:es)if(e.t==0){auto x=rows[e.p];x.push_back(e.ca);sort(x.begin(),x.end());rows[e.c]=x;}
 u64 in=0,term=0,it[3]={},tt[3]={};for(auto&e:es){int cl=0;for(auto m:rows[e.p])cl+=cost(pc(m));int cc=cost(pc(e.ca));if(cl+cc<=21){in++;it[e.t]++;}else{term++;tt[e.t]++;}}
 cerr<<"internal "<<in<<" types "<<it[0]<<","<<it[1]<<","<<it[2]<<" terminal "<<term<<" types "<<tt[0]<<","<<tt[1]<<","<<tt[2]<<"\n";
}
