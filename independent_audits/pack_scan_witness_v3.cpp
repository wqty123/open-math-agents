#include <bits/stdc++.h>
using namespace std;using u8=uint8_t;using u16=uint16_t;using u32=uint32_t;using u64=uint64_t;
struct BW{vector<u8> b;u64 bit=0;void put(u64 x,int n){for(int i=0;i<n;i++,bit++){if((bit%8)==0)b.push_back(0);if((x>>i)&1)b[bit/8]|=1u<<(bit%8);}}};
struct BR{const vector<u8>&b;u64 bit=0;u64 get(int n){u64 x=0;for(int i=0;i<n;i++,bit++)if((b[bit/8]>>(bit%8))&1)x|=1ull<<i;return x;}};
int main(){
 string in="/tmp/e19scanprod/compact_scan_witness_internal_cap32768",outdir="/tmp/e19scanprod/packed_scan_witness_internal_cap32768";filesystem::create_directories(outdir);
 ofstream ix(outdir+"/index.jsonl");u64 totbytes=0,bad=0;u32 totp=0,tote=0;
 for(int sh=0;sh<388;sh++){
  string path=in+"/shard"+to_string(sh)+".swbin";ifstream f(path,ios::binary);vector<u8>d((istreambuf_iterator<char>(f)),{});
  u32 np,npe,ne;memcpy(&np,d.data()+20,4);memcpy(&npe,d.data()+24,4);memcpy(&ne,d.data()+28,4);size_t pos=96;
  vector<u64> perm5(npe);for(u32 i=0;i<npe;i++){memcpy(&perm5[i],d.data()+pos,8);pos+=8;}
  vector<u64> perm4(npe);for(u32 z=0;z<npe;z++){u64 w=0;for(int i=0;i<13;i++)w|=((perm5[z]>>(5*i))&31)<<(4*i);perm4[z]=w;}
  struct P{u32 st,ec;u8 k;vector<u16> rows,wids;};vector<P> ps(np);u32 lines=0;
  for(auto&p:ps){memcpy(&p.st,d.data()+pos,4);p.k=d[pos+4];memcpy(&p.ec,d.data()+pos+6,2);pos+=8;p.rows.resize(p.k);for(int j=0;j<p.k;j++){memcpy(&p.rows[j],d.data()+pos,2);pos+=2;}lines+=p.k;p.wids.resize(p.ec);for(u32 j=0;j<p.ec;j++){memcpy(&p.wids[j],d.data()+pos,2);pos+=2;}}
  if(pos!=d.size()){cerr<<"bad input length shard "<<sh<<"\n";return 1;}
  int bw=max(1,(int)(npe<=1?1:32-__builtin_clz(npe-1)));BW rb,wb;for(auto&p:ps){for(auto m:p.rows)rb.put(m,13);for(auto w:p.wids)wb.put(w,bw);}
  u64 permoff=96,metaoff=permoff+8ull*npe,rowoff=metaoff+8ull*np,witoff=rowoff+rb.b.size(),total=witoff+wb.b.size();
  string op=outdir+"/shard"+to_string(sh)+".swb3";ofstream out(op,ios::binary);u8 h[96]={};memcpy(h,"E19SCWITP003",12);auto w32=[&](int at,u32 x){memcpy(h+at,&x,4);};auto w64=[&](int at,u64 x){memcpy(h+at,&x,8);};
  w32(12,3);w32(16,sh);w32(20,np);w32(24,npe);w32(28,ne);w32(32,bw);w32(36,lines);w64(40,permoff);w64(48,metaoff);w64(56,rowoff);w64(64,witoff);w64(72,total);out.write((char*)h,96);
  for(u64 w:perm4)out.write((char*)&w,8);
  for(auto&p:ps){u8 z=0;out.write((char*)&p.st,4);out.write((char*)&p.k,1);out.write((char*)&z,1);out.write((char*)&p.ec,2);}
  out.write((char*)rb.b.data(),rb.b.size());out.write((char*)wb.b.data(),wb.b.size());
  // decode validation
  BR rr{rb.b},ww{wb.b};for(auto&p:ps){for(auto m:p.rows)if(rr.get(13)!=m)bad++;for(auto w:p.wids)if(ww.get(bw)!=w)bad++;}
  totbytes+=total;totp+=np;tote+=ne;ix<<"{\"shard\":"<<sh<<",\"path\":\"shard"<<sh<<".swb3\",\"positive_parents\":"<<np<<",\"internal_witnesses\":"<<ne<<",\"permutations\":"<<npe<<",\"lines\":"<<lines<<",\"witness_bitwidth\":"<<bw<<",\"bytes\":"<<total<<"}\n";
 }
 ofstream sm(outdir+"/summary.json");sm<<"{\"schema\":\"erdos19-packed-scan-internal-witness-parentkey-cap32768-v3\",\"shards\":388,\"events\":12664768,\"bitpacking\":\"lsb-first byte bitstream; rows 13bits; witness ids shard bitwidth; perms canonical 4bit-nibble u64\"}\n";
 cerr<<"packed v2 bytes "<<totbytes<<" parents "<<totp<<" events "<<tote<<" decodebad "<<bad<<"\n";return bad?1:0;
}
