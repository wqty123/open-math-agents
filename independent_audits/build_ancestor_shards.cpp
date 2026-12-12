#include <bits/stdc++.h>
using namespace std;using u64=unsigned long long;using u32=uint32_t;
static inline void put128le(unsigned char*out,unsigned __int128 x){for(int i=0;i<16;i++)out[i]=(unsigned char)(x>>(8*i));}
static inline unsigned __int128 parse128(const string&s){unsigned __int128 r=0;for(char c:s)if(isdigit(c))r=r*10+(c-'0');return r;}
int main(int argc,char**argv){
 string base=argc>1?argv[1]:"/tmp/e19scanprod/manifest_cap6144";string outdir=argc>2?argv[2]:base+"/ancestor_evidence";filesystem::create_directories(outdir);
 const u32 NS=7256376;ifstream ef("/tmp/sicm0001_edges.bin",ios::binary);vector<unsigned char>eb((istreambuf_iterator<char>(ef)),{});size_t ne=eb.size()/24;
 vector<u32> par(NS,0);vector<uint16_t> defcand(NS,0);vector<uint8_t> lvl(NS,0);vector<char> def(NS,0);def[0]=1;
 for(size_t z=0;z<ne;z++){auto q=eb.data()+z*24;u32 p,c;uint16_t ca;memcpy(&p,q,4);memcpy(&c,q+4,4);memcpy(&ca,q+8,2);if(q[10]==0){if(def[c]){cerr<<"dup def\n";return 1;}par[c]=p;defcand[c]=ca;lvl[c]=lvl[p]+1;def[c]=1;}}
 vector<u32> rowstate;rowstate.reserve(7157240);vector<char> istarget(NS,0);ifstream rf("/tmp/target_rows_sicm0001.bin",ios::binary);while(1){u32 gi,ord;unsigned char k0,res;rf.read((char*)&gi,4);rf.read((char*)&ord,4);rf.read((char*)&k0,1);rf.read((char*)&res,1);if(!rf)break;rf.seekg(2*k0,ios::cur);rowstate.push_back(gi);istarget[gi]=1;}
 struct Seg{u32 shard,off,rc,support;unsigned __int128 lo,hi;};vector<Seg> segs;ifstream mf(base+"/shards.jsonl");string line;while(getline(mf,line)){auto getu=[&](string key)->u32{auto p=line.find(key);p+=key.size();return (u32)stoull(line.substr(p));};auto getbig=[&](string key){auto p=line.find(key);p+=key.size();size_t q=p;while(q<line.size()&&isdigit(line[q]))q++;return parse128(line.substr(p,q-p));};segs.push_back({getu("\"shard\":"),getu("\"ordinal_offset\":"),getu("\"row_count\":"),getu("\"support\":"),getbig("\"lo\":"),getbig("\"hi\":")});}
 ifstream ofb(base+"/ordinals_u32.bin",ios::binary);vector<u32> ord(rowstate.size());ofb.read((char*)ord.data(),4*ord.size());
 vector<u32> slot(NS,0xffffffff);vector<u32> nodes;nodes.reserve(30000);ofstream index(outdir+"/index.jsonl");
 u64 totalbytes=0;u32 maxnodes=0,maxslots=0;
 for(auto sg:segs){
  nodes.clear();
  for(u32 z=0;z<sg.rc;z++){u32 x=rowstate[ord[sg.off+z]];while(true){if(slot[x]==0xffffffff){slot[x]=0xfffffffe;nodes.push_back(x);}if(x==0)break;x=par[x];}}
  sort(nodes.begin(),nodes.end());
  for(u32 i=0;i<nodes.size();i++)slot[nodes[i]]=i;
  if(nodes.size()>65535){cerr<<"slot overflow shard "<<sg.shard<<" nodes "<<nodes.size()<<"\n";return 1;}
  string path=outdir+"/shard"+to_string(sg.shard)+".ancbin";ofstream out(path,ios::binary);unsigned char hdr[96]={};memcpy(hdr,"E19SHANC0001",12);auto w32=[&](int at,u32 x){memcpy(hdr+at,&x,4);};w32(12,1);w32(16,16);w32(20,(u32)nodes.size());w32(24,sg.rc);w32(28,sg.shard);w32(32,sg.support);put128le(hdr+40,sg.lo);put128le(hdr+56,sg.hi);out.write((char*)hdr,96);
  for(u32 st:nodes){unsigned char r[16]={};memcpy(r,&st,4);memcpy(r+4,&par[st],4);memcpy(r+8,&defcand[st],2);r[10]=(unsigned char)lvl[st];r[11]=istarget[st]?1:0;uint16_t ps=st==0?65535:(uint16_t)slot[par[st]];memcpy(r+12,&ps,2);out.write((char*)r,16);}
  vector<u32> ts;ts.reserve(sg.rc);for(u32 z=0;z<sg.rc;z++){u32 st=rowstate[ord[sg.off+z]];ts.push_back(slot[st]);}
  out.write((char*)ts.data(),4*ts.size());
  u64 bytes=96+16ull*nodes.size()+4ull*ts.size();totalbytes+=bytes;maxnodes=max(maxnodes,(u32)nodes.size());maxslots=max(maxslots,(u32)nodes.size());
  index<<"{\"shard\":"<<sg.shard<<",\"path\":\"shard"<<sg.shard<<".ancbin\",\"nodes\":"<<nodes.size()<<",\"targets\":"<<sg.rc<<",\"bytes\":"<<bytes<<"}\n";
  for(u32 st:nodes)slot[st]=0xffffffff;
 }
 index.close();ofstream sm(outdir+"/summary.json");sm<<"{\"schema\":\"erdos19-ancestor-evidence-v1\",\"shards\":"<<segs.size()<<",\"total_bytes\":"<<totalbytes<<",\"max_nodes\":"<<maxnodes<<",\"format\":\"96-byte header; node records 16 bytes; target slots u32\"}\n";
 cerr<<"shards "<<segs.size()<<" totalbytes "<<totalbytes<<" maxnodes "<<maxnodes<<" out "<<outdir<<"\n";
}
