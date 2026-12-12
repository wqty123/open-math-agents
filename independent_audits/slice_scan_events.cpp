#include <bits/stdc++.h>
using namespace std;using u64=unsigned long long;using u32=uint32_t;
int main(){
 string dir="/tmp/e19scanprod/manifest_scan_events_parentkey_cap16384";string outdir=dir+"/edge_slices";filesystem::create_directories(outdir);
 ifstream af(dir+"/assignments_by_state.bin",ios::binary);vector<u32> shardOf(7256376);for(u32 i=0;i<7256376;i++){u32 sh,hi,pad;uint64_t lo;af.read((char*)&sh,4);af.read((char*)&hi,4);af.read((char*)&pad,4);af.read((char*)&lo,8);shardOf[i]=sh;}
 ifstream ef("/tmp/e19scanprod/sicm0001_edges_v1.bin",ios::binary);ef.seekg(20);u32 ne;ef.read((char*)&ne,4);ef.seekg(96);
 vector<vector<array<unsigned char,24>>> ev(776);for(u32 z=0;z<ne;z++){array<unsigned char,24> r{};ef.read((char*)r.data(),24);u32 p;memcpy(&p,r.data(),4);u32 sh=shardOf[p];if(sh>=776){cerr<<"bad parent shard "<<p<<"\n";return 1;}ev[sh].push_back(r);}
 // stable sort by parent state, preserving original candidate-major order within equal parent
 for(u32 sh=0;sh<776;sh++)stable_sort(ev[sh].begin(),ev[sh].end(),[](auto&a,auto&b){u32 x,y;uint16_t ca,cb;memcpy(&x,a.data(),4);memcpy(&y,b.data(),4);memcpy(&ca,a.data()+8,2);memcpy(&cb,b.data()+8,2);return tie(x,ca)<tie(y,cb);});
 ofstream ix(outdir+"/index.jsonl");u64 total=0,badct=0;
 for(u32 sh=0;sh<776;sh++){string path=outdir+"/shard"+to_string(sh)+".evbin";ofstream out(path,ios::binary);unsigned char h[96]={};memcpy(h,"E19SLEVT0001",12);auto w32=[&](int at,u32 x){memcpy(h+at,&x,4);};w32(12,1);w32(16,24);w32(20,(u32)ev[sh].size());w32(24,sh);out.write((char*)h,96);for(auto&r:ev[sh])out.write((char*)r.data(),24);u64 bytes=96+24ull*ev[sh].size();total+=bytes;u32 last=0;bool first=true,sorted=true;u32 nodes=0;for(auto&r:ev[sh]){u32 p;memcpy(&p,r.data(),4);if(first||p!=last){nodes++;if(!first&&p<last)sorted=false;last=p;first=false;}}if(!sorted)badct++;ix<<"{\"shard\":"<<sh<<",\"path\":\"shard"<<sh<<".evbin\",\"events\":"<<ev[sh].size()<<",\"positive_parents\":"<<nodes<<",\"bytes\":"<<bytes<<"}\n";}
 cerr<<"wrote slices totalbytes "<<total<<" badsorted "<<badct<<"\n";
}
