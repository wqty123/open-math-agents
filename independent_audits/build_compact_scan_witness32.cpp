#include <bits/stdc++.h>
using namespace std;using u8=uint8_t;using u32=uint32_t;using u16=uint16_t;using u64=uint64_t;
struct E{u32 p,c;u16 ca;uint8_t t;u64 pm;};
static inline u16 app4(u64 w,u16 b){u16 out=0;for(int i=0;i<13;i++)if(b&(1<<i))out|=1<<((w>>(4*i))&15);return out;}
static inline vector<u16> derive(vector<u16> bs,u16 b,u64 w){vector<u16>x=bs;x.push_back(b);for(auto&v:x)v=app4(w,v);sort(x.begin(),x.end());return x;}
static inline u64 conv5(u64 w){u64 o=0;for(int i=0;i<13;i++)o|=((w>>(4*i))&15)<<(5*i);return o;}
static inline bool permok4(u64 w){int seen=0;for(int i=0;i<13;i++){int x=(w>>(4*i))&15;if(x>=13||(seen&(1<<x)))return false;seen|=1<<x;}return true;}
int main(){
 string dir="/tmp/e19scanprod/manifest_scan_events_parentkey_cap32768";string outdir="/tmp/e19scanprod/compact_scan_witness_cap32768";filesystem::create_directories(outdir);
 ifstream af(dir+"/assignments_by_state.bin",ios::binary);vector<u32> shof(7256376,0xffffffff);for(u32 i=0;i<7256376;i++){u32 sh,hi,pad;u64 lo;af.read((char*)&sh,4);af.read((char*)&hi,4);af.read((char*)&pad,4);af.read((char*)&lo,8);shof[i]=sh;}
 ifstream ef("/tmp/e19scanprod/sicm0001_edges_v1.bin",ios::binary);ef.seekg(20);u32 ne;ef.read((char*)&ne,4);ef.seekg(96);vector<E> es(ne);
 for(u32 z=0;z<ne;z++){unsigned char r[24];ef.read((char*)r,24);memcpy(&es[z].p,r,4);memcpy(&es[z].c,r+4,4);memcpy(&es[z].ca,r+8,2);es[z].t=r[10];memcpy(&es[z].pm,r+16,8);}
 vector<vector<u16>> rows(7256376);rows[0]={};for(auto&e:es)if(e.t==0){auto x=rows[e.p];x.push_back(e.ca);sort(x.begin(),x.end());rows[e.c]=x;}
 vector<vector<E>> ev(388);for(auto&e:es){u32 sh=shof[e.p];if(sh>=388){cerr<<"bad shard parent\n";return 1;}ev[sh].push_back(e);}
 u64 I=0;for(int x=0;x<13;x++)I|=(u64)x<<(4*x);
 ofstream ix(outdir+"/index.jsonl");u64 totalbytes=0,badchild=0,badperm=0,totalparents=0;
 for(u32 sh=0;sh<388;sh++){
  auto &v=ev[sh];sort(v.begin(),v.end(),[](auto&a,auto&b){return tie(a.p,a.ca)<tie(b.p,b.ca);});
  map<u64,u32> dct;vector<u64> perms;auto getid=[&](u64 pm4)->u32{u64 eff=pm4?pm4:I;if(!permok4(eff)){badperm++;return 0;}u64 w=conv5(eff);auto it=dct.find(w);if(it!=dct.end())return it->second;u32 id=perms.size();dct[w]=id;perms.push_back(w);return id;};
  getid(I); // index 0 identity in 5-bit encoding
  vector<u32> witness;witness.reserve(v.size());for(auto&e:v){u32 id=getid(e.pm);witness.push_back(id);}
  if(perms.size()>=65536){cerr<<"perm dictionary overflow shard "<<sh<<"\n";return 1;}
  vector<u32> parents;for(auto&e:v)if(parents.empty()||parents.back()!=e.p)parents.push_back(e.p);
  string path=outdir+"/shard"+to_string(sh)+".swbin";ofstream out(path,ios::binary);
  unsigned char h[96]={};memcpy(h,"E19SCWIT0001",12);auto w32=[&](int at,u32 x){memcpy(h+at,&x,4);};w32(12,1);w32(16,sh);w32(20,(u32)parents.size());w32(24,(u32)perms.size());w32(28,(u32)v.size());out.write((char*)h,96);for(u64 w:perms)out.write((char*)&w,8);
  u64 events_written=0;size_t pos=0;u64 bytes=96+8ull*perms.size();
  for(u32 p:parents){
   size_t st=pos;while(pos<v.size()&&v[pos].p==p)pos++;size_t cnt=pos-st;events_written+=cnt;
   if(cnt==0||cnt>65535||rows[p].size()>255){cerr<<"record overflow\n";return 1;}
   u8 k=rows[p].size(),z=0;u16 ec=cnt;out.write((char*)&p,4);out.write((char*)&k,1);out.write((char*)&z,1);out.write((char*)&ec,2);bytes+=8;
   for(u16 m:rows[p])out.write((char*)&m,2);bytes+=2ull*k;
   for(size_t q=st;q<pos;q++){
    u16 wid=witness[q];out.write((char*)&wid,2);bytes+=2;
    u64 eff=v[q].pm?v[q].pm:I;if(derive(rows[p],v[q].ca,eff)!=rows[v[q].c])badchild++;
   }
  }
  totalparents+=parents.size();totalbytes+=bytes;
  ix<<"{\"shard\":"<<sh<<",\"path\":\"shard"<<sh<<".swbin\",\"positive_parents\":"<<parents.size()<<",\"events\":"<<v.size()<<",\"permutations\":"<<perms.size()<<",\"bytes\":"<<bytes<<"}\n";
 }
 ofstream sm(outdir+"/summary.json");sm<<"{\"schema\":\"erdos19-compact-scan-witness-parentkey-cap32768-v1\",\"shards\":388,\"events\":"<<ne<<",\"format\":\"header96+u64perm5dictionary+parent-records(state,linecount,eventcount,lines,witnessids)\",\"witness_order\":\"parent-state asc, candidate mask numeric asc\"}\n";
 cerr<<"compact witness wrote bytes "<<totalbytes<<" parents "<<totalparents<<" badchild "<<badchild<<" badperm "<<badperm<<"\n";
 return badchild||badperm?1:0;
}
