#include <bits/stdc++.h>
using namespace std;using u8=uint8_t;using u16=uint16_t;using u32=uint32_t;using u64=uint64_t;using u128=unsigned __int128;
struct Key{u32 hi;u64 lo;bool operator<(const Key&o)const{return hi<o.hi||(hi==o.hi&&lo<o.lo);}bool operator==(const Key&o)const{return hi==o.hi&&lo==o.lo;}};
struct E{u32 p,c;u16 ca;uint8_t t;u64 pm;};
struct BW{vector<u8>b;u64 bit=0;void put(u64 x,int n){for(int i=0;i<n;i++,bit++){if((bit%8)==0)b.push_back(0);if((x>>i)&1)b[bit/8]|=1u<<(bit%8);}}};
struct BR{const vector<u8>&b;u64 bit=0;u64 get(int n){u64 x=0;for(int i=0;i<n;i++,bit++)if((b[bit/8]>>(bit%8))&1)x|=1ull<<i;return x;}};
static inline int costof(int s){return s==3?2:s==4?5:9;}
static inline int costL(const vector<u16>&rs){int z=0;for(auto m:rs)z+=costof(__builtin_popcount(m));return z;}
static inline Key key3(const vector<u16>&rs){
 u64 v0[13]={},v1[13]={},v2[13]={},v3[13]={};int n=rs.size();vector<u64> e0(n),e1(n),e2(n),e3(n);
 for(int v=0;v<13;v++){int deg=0,c3=0,c4=0,c5=0;for(auto m:rs)if(m&(1<<v)){deg++;int pc=__builtin_popcount(m);if(pc==3)c3++;else if(pc==4)c4++;else if(pc==5)c5++;}v0[v]=deg+12*c3+144*c4+1728*c5;}
 for(int i=0;i<n;i++)e0[i]=__builtin_popcount(rs[i]);
 auto sync=[&](u64 vc[13],vector<u64>&ec,u64 vo[13],vector<u64>&eo){for(int v=0;v<13;v++){u64 z=vc[v];for(int i=0;i<n;i++)if(rs[i]&(1<<v)){u64 x=ec[i];z+=x*x+1234577*x+891011;}vo[v]=z;}for(int i=0;i<n;i++){u64 z=ec[i];for(int v=0;v<13;v++)if(rs[i]&(1<<v)){u64 x=vc[v];z+=x*x+314159*x+271828;}eo[i]=z;}};
 sync(v0,e0,v1,e1);sync(v1,e1,v2,e2);sync(v2,e2,v3,e3);unsigned uu=0;for(auto m:rs)uu|=m;int s=__builtin_popcount(uu);u64 low=n+13ull*s;for(int v=0;v<13;v++){u64 x=v3[v];low+=x*x+161803*x;}for(int i=0;i<n;i++){u64 x=e3[i];low+=3*x*x+891011*x;}u128 out=((u128)(s*16+n)<<64)|low;return{(u32)(out>>64),(u64)out};
}
static inline u16 app4(u64 w,u16 b){u16 out=0;for(int i=0;i<13;i++)if(b&(1<<i))out|=1<<((w>>(4*i))&15);return out;}
static inline vector<u16> derive(vector<u16> bs,u16 b,u64 w){vector<u16>x=bs;x.push_back(b);for(auto&v:x)v=app4(w,v);sort(x.begin(),x.end());return x;}
static inline u64 conv5(u64 w){u64 o=0;for(int i=0;i<13;i++)o|=((w>>(4*i))&15)<<(5*i);return o;}
static inline bool permok4(u64 w){int seen=0;for(int i=0;i<13;i++){int x=(w>>(4*i))&15;if(x>=13||(seen&(1<<x)))return false;seen|=1<<x;}return true;}
static inline void write128(ostream&o,u128 x){if(!x){o<<0;return;}string z;while(x){z.push_back('0'+x%10);x/=10;}reverse(z.begin(),z.end());o<<z;}
int main(){
 const u32 CAP=32768;string outdir="/tmp/e19scanprod/packed_scan_internal_nodes_cap32768_v4";filesystem::create_directories(outdir);
 ifstream ef("/tmp/e19scanprod/sicm0001_edges_v1.bin",ios::binary);ef.seekg(20);u32 ne;ef.read((char*)&ne,4);ef.seekg(96);vector<E> es(ne);for(u32 z=0;z<ne;z++){u8 r[24];ef.read((char*)r,24);memcpy(&es[z].p,r,4);memcpy(&es[z].c,r+4,4);memcpy(&es[z].ca,r+8,2);es[z].t=r[10];memcpy(&es[z].pm,r+16,8);}
 vector<vector<u16>> rows(7256376);rows[0]={};for(auto&e:es)if(e.t==0){auto x=rows[e.p];x.push_back(e.ca);sort(x.begin(),x.end());rows[e.c]=x;}
 vector<Key> ks(7256376);for(u32 i=0;i<7256376;i++)ks[i]=key3(rows[i]);
 vector<vector<E>> pin(7256376);u64 ni=0,badchild=0,badperm=0;u64 I=0;for(int x=0;x<13;x++)I|=(u64)x<<(4*x);
 for(auto&e:es)if(costL(rows[e.p])+costof(__builtin_popcount(e.ca))<=21){pin[e.p].push_back(e);ni++;u64 eff=e.pm?e.pm:I;if(!permok4(eff))badperm++;if(derive(rows[e.p],e.ca,eff)!=rows[e.c])badchild++;}
 for(auto&v:pin)sort(v.begin(),v.end(),[](auto&a,auto&b){return a.ca<b.ca;});
 vector<pair<Key,u32>> ps;for(u32 st=0;st<7256376;st++)if(!pin[st].empty())ps.push_back({ks[st],st});sort(ps.begin(),ps.end(),[](auto&a,auto&b){return a.first<b.first||(a.first==b.first&&a.second<b.second);});
 // key-complete shard assignment by internal witness count
 vector<u32> shardOf(7256376,0xffffffff);vector<u128> firstkey;vector<u32> shEV,shN,shL;size_t ii=0;u32 sid=0;u64 cure=0,curn=0,curl=0;u128 curfirst=0;
 while(ii<ps.size()){size_t jj=ii+1;while(jj<ps.size()&&ps[jj].first==ps[ii].first)jj++;u64 ge=0,gn=0,gl=0;for(size_t z=ii;z<jj;z++){ge+=pin[ps[z].second].size();gn++;gl+=rows[ps[z].second].size();}u128 bv=((u128)ps[ii].first.hi<<64)|ps[ii].first.lo;if(cure&&cure+ge>CAP){firstkey.push_back(curfirst);shEV.push_back(cure);shN.push_back(curn);shL.push_back(curl);sid++;cure=curn=curl=0;}if(!cure)curfirst=bv;for(size_t z=ii;z<jj;z++)shardOf[ps[z].second]=sid;cure+=ge;curn+=gn;curl+=gl;ii=jj;}
 if(cure){firstkey.push_back(curfirst);shEV.push_back(cure);shN.push_back(curn);shL.push_back(curl);sid++;}
 u32 NSH=sid;cerr<<"shards "<<NSH<<" internal "<<ni<<" nodes "<<ps.size()<<"\n";
 vector<vector<u32>> bysh(NSH);for(auto x:ps)bysh[shardOf[x.second]].push_back(x.second);for(auto&v:bysh)sort(v.begin(),v.end());
 ofstream pf(outdir+"/parent_states_sorted_u32.bin",ios::binary);for(auto x:ps)pf.write((char*)&x.second,4);
 ofstream af(outdir+"/assignments_by_state.bin",ios::binary);for(u32 st=0;st<7256376;st++){u32 sh=shardOf[st],hi=ks[st].hi,pad=0;u64 lo=ks[st].lo;af.write((char*)&sh,4);af.write((char*)&hi,4);af.write((char*)&pad,4);af.write((char*)&lo,8);}
 ofstream shj(outdir+"/shards.jsonl");u128 rootb=(u128)220<<64;
 ofstream ix(outdir+"/index.jsonl");u64 totalbytes=0,totalnodes=0;
 for(u32 sh=0;sh<NSH;sh++){
  map<u64,u32> dct;vector<u64> perms;auto getid=[&](u64 pm4){u64 eff=pm4?pm4:I;u64 w=conv5(eff);auto it=dct.find(w);if(it!=dct.end())return it->second;u32 id=perms.size();dct[w]=id;perms.push_back(w);return id;};getid(I);
  vector<u32> &nodes=bysh[sh];vector<vector<u32>> wids(nodes.size());u32 lines=0,events=0;
  for(size_t pi=0;pi<nodes.size();pi++){u32 p=nodes[pi];lines+=rows[p].size();for(auto&e:pin[p])wids[pi].push_back(getid(e.pm));events+=pin[p].size();}
  int bw=max(1,(int)(perms.size()<=1?1:32-__builtin_clz(perms.size()-1)));BW rb,wb;
  for(size_t pi=0;pi<nodes.size();pi++){u32 p=nodes[pi];for(u16 m:rows[p])rb.put(m,13);for(u32 w:wids[pi])wb.put(w,bw);}
  u64 permoff=96,metaoff=permoff+8ull*perms.size(),rowoff=metaoff+8ull*nodes.size(),witoff=rowoff+rb.b.size(),total=witoff+wb.b.size();
  string op=outdir+"/shard"+to_string(sh)+".swb4";ofstream out(op,ios::binary);u8 h[96]={};memcpy(h,"E19SCWITP004",12);auto w32=[&](int at,u32 x){memcpy(h+at,&x,4);};auto w64=[&](int at,u64 x){memcpy(h+at,&x,8);};
  w32(12,4);w32(16,sh);w32(20,nodes.size());w32(24,perms.size());w32(28,events);w32(32,bw);w32(36,lines);w64(40,permoff);w64(48,metaoff);w64(56,rowoff);w64(64,witoff);w64(72,total);out.write((char*)h,96);
  for(u64 w:perms)out.write((char*)&w,8);
  for(size_t pi=0;pi<nodes.size();pi++){u32 p=nodes[pi];u8 k=rows[p].size(),z=0;u16 ec=pin[p].size();out.write((char*)&p,4);out.write((char*)&k,1);out.write((char*)&z,1);out.write((char*)&ec,2);}
  out.write((char*)rb.b.data(),rb.b.size());out.write((char*)wb.b.data(),wb.b.size());
  // decode roundtrip validation
  BR rr{rb.b},ww{wb.b};u32 bad=0;for(size_t pi=0;pi<nodes.size();pi++){u32 p=nodes[pi];for(u16 m:rows[p])if(rr.get(13)!=m)bad++;for(u32 w:wids[pi])if(ww.get(bw)!=w)bad++;}
  if(bad){cerr<<"decode bad shard "<<sh<<"\n";return 1;}
  totalbytes+=total;totalnodes+=nodes.size();
  ix<<"{\"shard\":"<<sh<<",\"path\":\"shard"<<sh<<".swb4\",\"scan_nodes\":"<<nodes.size()<<",\"internal_witnesses\":"<<events<<",\"permutations\":"<<perms.size()<<",\"lines\":"<<lines<<",\"witness_bitwidth\":"<<bw<<",\"bytes\":"<<total<<"}\n";
  shj<<"{\"shard\":"<<sh<<",\"kind\":\"scan_internal_nodes_parentkey_modpoly3_keycomplete\",\"lo\":";write128(shj,sh==0?0:firstkey[sh]);shj<<",\"hi\":";write128(shj,sh+1<NSH?firstkey[sh+1]:rootb);shj<<",\"scan_node_count\":"<<nodes.size()<<",\"internal_witness_count\":"<<events<<",\"line_count\":"<<lines<<",\"permutation_count\":"<<perms.size()<<",\"capacity_internal_witnesses\":"<<CAP<<",\"key_spec\":\"modpoly-r3-w64\"}\n";
 }
 ofstream sm(outdir+"/summary.json");sm<<"{\"schema\":\"erdos19-scan-internal-nodes-parentkey-cap32768-v4\",\"shards\":"<<NSH<<",\"scan_nodes\":"<<totalnodes<<",\"internal_witnesses\":"<<ni<<",\"terminal_edges_deferred\":10209743,\"badchild\":"<<badchild<<",\"badperm\":"<<badperm<<"}\n";
 cerr<<"v4 wrote bytes "<<totalbytes<<" nodes "<<totalnodes<<" internal "<<ni<<" badchild "<<badchild<<" badperm "<<badperm<<"\n";return badchild||badperm?1:0;
}
