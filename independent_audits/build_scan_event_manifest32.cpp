#include <bits/stdc++.h>
using namespace std;using u64=unsigned long long;using u32=uint32_t;
struct Key{u32 hi;u64 lo;bool operator<(Key const&o)const{return tie(hi,lo)<tie(o.hi,o.lo);}bool operator==(Key const&o)const{return hi==o.hi&&lo==o.lo;}};
static inline u64 vp(u64 x){return x*x+1234577ULL*x+891011ULL;}
static inline u64 ep(u64 x){return x*x+314159ULL*x+271828ULL;}
static inline u64 fvp(u64 x){return x*x+161803ULL*x;}
static inline u64 fep(u64 x){return 3ULL*x*x+891011ULL*x;}
static inline Key key3(int K,const uint16_t*ms){
 int deg[13]={},inc[13][11],in[13]={},esz[11],ev[11][5];unsigned un=0;
 for(int i=0;i<K;i++){int m=ms[i];un|=m;esz[i]=__builtin_popcount((unsigned)m);int z=0;for(int v=0;v<13;v++)if((m>>v)&1){deg[v]++;inc[v][in[v]++]=i;ev[i][z++]=v;}}
 u64 vc[13],ec[11],nv[13],ne[11];
 for(int v=0;v<13;v++){int c3=0,c4=0,c5=0;for(int j=0;j<in[v];j++){int q=esz[inc[v][j]];if(q==3)c3++;else if(q==4)c4++;else if(q==5)c5++;}vc[v]=deg[v]+12ULL*c3+144ULL*c4+1728ULL*c5;}
 for(int i=0;i<K;i++)ec[i]=esz[i];
 for(int round=0;round<3;round++){
  for(int v=0;v<13;v++){u64 h=vc[v];for(int j=0;j<in[v];j++)h+=vp(ec[inc[v][j]]);nv[v]=h;}
  for(int i=0;i<K;i++){u64 h=ec[i];for(int j=0;j<esz[i];j++)h+=ep(vc[ev[i][j]]);ne[i]=h;}
  memcpy(vc,nv,sizeof vc);memcpy(ec,ne,sizeof ec);
 }
 int supp=__builtin_popcount(un);u64 low=(u64)K+13ULL*supp;
 for(int v=0;v<13;v++)low+=fvp(vc[v]);
 for(int i=0;i<K;i++)low+=fep(ec[i]);
 return {(u32)(supp*16+K),low};
}
static inline void put128le(unsigned char*out,unsigned __int128 x){for(int i=0;i<16;i++)out[i]=(unsigned char)(x>>(8*i));}
static inline unsigned __int128 parse128(const string&s){unsigned __int128 r=0;for(char c:s)if(isdigit(c))r=r*10+(c-'0');return r;}
struct E{u32 p,ch;uint16_t cand;uint8_t typ;u64 perm;};
int main(int argc,char**argv){
 string base=argc>1?argv[1]:"/tmp/e19scanprod/manifest_cap4096";string edgefile=argc>2?argv[2]:"/tmp/e19scanprod/sicm0001_edges_v1.bin";
 const u32 NS=7256376;ifstream ef(edgefile,ios::binary);vector<unsigned char>eb((istreambuf_iterator<char>(ef)),{});if(eb.size()<96||memcmp(eb.data(),"E19XEDGE0001",12)){cerr<<"bad edge header\n";return 1;}size_t ne=(eb.size()-96)/24;if((eb.size()-96)%24){cerr<<"bad edge size\n";return 1;}
 vector<E> es(ne);vector<u32> par(NS,0);vector<uint16_t> defcand(NS,0);vector<char> def(NS,0);def[0]=1;
 for(size_t z=0;z<ne;z++){auto q=eb.data()+96+z*24;memcpy(&es[z].p,q,4);memcpy(&es[z].ch,q+4,4);memcpy(&es[z].cand,q+8,2);es[z].typ=q[10];memcpy(&es[z].perm,q+16,8);if(es[z].typ==0){par[es[z].ch]=es[z].p;defcand[es[z].ch]=es[z].cand;def[es[z].ch]=1;}}
 cerr<<"edges loaded "<<ne<<"\n";
 vector<array<uint16_t,11>> rows(NS);vector<uint8_t> kk(NS,0);rows[0].fill(0);
 for(u32 c=1;c<NS;c++){if(!def[c]||par[c]>=c){cerr<<"bad type0 forest at "<<c<<"\n";return 1;}u32 p=par[c];rows[c].fill(0);kk[c]=kk[p]+1;for(int i=0;i<kk[p];i++)rows[c][i]=rows[p][i];rows[c][kk[p]]=defcand[c];sort(rows[c].begin(),rows[c].begin()+kk[c]);}
 cerr<<"rows reconstructed\n";
 vector<Key> ks(NS);for(u32 i=0;i<NS;i++)ks[i]=key3(kk[i],rows[i].data());cerr<<"keys computed\n";
 // CSR incoming edges
 vector<u32> inct(NS,0);for(auto&e:es)inct[e.ch]++;vector<u32> off(NS+1,0);for(u32 i=0;i<NS;i++)off[i+1]=off[i]+inct[i];vector<u32> cur(off.begin(),off.end());struct IE{u32 p;uint16_t cand;uint8_t typ;u64 perm;};vector<IE> inc(ne);for(auto&e:es)inc[cur[e.ch]++]={e.p,e.cand,e.typ,e.perm};
 vector<u32> minp(NS,0xffffffff);vector<uint16_t> mincand(NS,0);vector<uint8_t> mint(NS,255);vector<u64> minperm(NS,0);
 for(u32 c=1;c<NS;c++){Key best{0xffffffff,~0ULL};for(u32 z=off[c];z<off[c+1];z++){auto&e=inc[z];if(ks[e.p]<best){best=ks[e.p];minp[c]=e.p;mincand[c]=e.cand;mint[c]=e.typ;minperm[c]=e.perm;}}if(minp[c]==0xffffffff){cerr<<"no incoming "<<c<<"\n";return 1;}}
 cerr<<"minimum parents selected\n";
 // terminal rows in file order; validate rows exactly
 vector<u32> rowstate;rowstate.reserve(7157240);vector<char> istarget(NS,0);u32 rowmaskbad=0;
 ifstream rf("/tmp/target_rows_sicm0001.bin",ios::binary);while(1){u32 gi,ord;unsigned char k0,res;rf.read((char*)&gi,4);rf.read((char*)&ord,4);rf.read((char*)&k0,1);rf.read((char*)&res,1);if(!rf)break;uint16_t ms[11]={};rf.read((char*)ms,2*k0);rowstate.push_back(gi);istarget[gi]=1;if(gi>=NS||kk[gi]!=k0||memcmp(ms,rows[gi].data(),2*k0))rowmaskbad++;}
 cerr<<"target rows "<<rowstate.size()<<" rowmaskbad "<<rowmaskbad<<"\n";if(rowmaskbad)return 1;
 // replicate assignment keys exactly
 ifstream ab("/tmp/minparent_modpoly3_assignments.bin",ios::binary);u64 assignbad=0;for(size_t z=0;z<rowstate.size();z++){u32 o,sp,hi,pad;u64 lo;ab.read((char*)&o,4);ab.read((char*)&sp,4);ab.read((char*)&hi,4);ab.read((char*)&pad,4);ab.read((char*)&lo,8);u32 st=rowstate[z];Key mk=ks[minp[st]];if(o!=z||mk.hi!=hi||mk.lo!=lo)assignbad++;}
 cerr<<"assignmentbad "<<assignbad<<"\n";if(assignbad)return 1;
 // manifest
 struct Seg{u32 shard,off,rc,support;unsigned __int128 lo,hi;};vector<Seg> segs;ifstream mf(base+"/shards.jsonl");string line;while(getline(mf,line)){auto getu=[&](string key)->u32{auto p=line.find(key);p+=key.size();return (u32)stoull(line.substr(p));};auto getbig=[&](string key){auto p=line.find(key);p+=key.size();size_t q=p;while(q<line.size()&&isdigit(line[q]))q++;return parse128(line.substr(p,q-p));};segs.push_back({getu("\"shard\":"),getu("\"ordinal_offset\":"),getu("\"row_count\":"),getu("\"support\":"),getbig("\"lo\":"),getbig("\"hi\":")});}
 ifstream ofb(base+"/ordinals_u32.bin",ios::binary);vector<u32> ord(rowstate.size());ofb.read((char*)ord.data(),4*ord.size());
 u64 terminalKeyBad=0;for(auto sg:segs)for(u32 z=0;z<sg.rc;z++){Key k2=ks[minp[rowstate[ord[sg.off+z]]]];unsigned __int128 kv=((unsigned __int128)k2.hi<<64)|k2.lo;if(!(sg.lo<=kv&&kv<sg.hi))terminalKeyBad++;}
 cerr<<"terminalMinParentKeyBad "<<terminalKeyBad<<"\n";if(terminalKeyBad)return 1;
 // scan-event slices by intrinsic parent key3 distribution
 vector<pair<Key,u32>> pk;pk.reserve(NS);for(u32 st=0;st<NS;st++)pk.push_back({ks[st],st});sort(pk.begin(),pk.end());
 vector<u32> outct0(NS,0);for(auto&e:es)outct0[e.p]++;
 for(u32 cap:{12288u,16384u}){
  vector<u32> gs;u32 cur=0,gmax=0;size_t ii=0;while(ii<pk.size()){size_t jj=ii+1;while(jj<pk.size()&&pk[jj].first==pk[ii].first)jj++;u32 gc=0;for(size_t z=ii;z<jj;z++)gc+=outct0[pk[z].second];gmax=max(gmax,gc);if(cur&&cur+gc>cap){gs.push_back(cur);cur=0;}cur+=gc;ii=jj;}if(cur)gs.push_back(cur);
  sort(gs.begin(),gs.end());double mean=0;for(u32 x:gs)mean+=x;mean/=gs.size();cerr<<"scanEventParentKey cap"<<cap<<" shards "<<gs.size()<<" mean "<<mean<<" min "<<gs.front()<<" p50 "<<gs[gs.size()/2]<<" p90 "<<gs[(gs.size()-1)*9/10]<<" max "<<gs.back()<<" maxSingleKeyEvents "<<gmax<<"\n";
 }
 // positive-scan parent node counts by intrinsic parent key
 for(u32 cap:{12288u,16384u}){
  vector<u32> gs;u32 cur=0,gmax=0;size_t ii=0;while(ii<pk.size()){size_t jj=ii+1;while(jj<pk.size()&&pk[jj].first==pk[ii].first)jj++;u32 gc=0;for(size_t z=ii;z<jj;z++)if(outct0[pk[z].second])gc++;gmax=max(gmax,gc);if(cur&&cur+gc>cap){gs.push_back(cur);cur=0;}cur+=gc;ii=jj;}if(cur)gs.push_back(cur);
  sort(gs.begin(),gs.end());double mean=0;for(u32 x:gs)mean+=x;mean/=gs.size();cerr<<"scanParentNodeKey cap"<<cap<<" shards "<<gs.size()<<" mean "<<mean<<" min "<<gs.front()<<" p50 "<<gs[gs.size()/2]<<" p90 "<<gs[(gs.size()-1)*9/10]<<" max "<<gs.back()<<" maxSingleKeyNodes "<<gmax<<"\n";
 }
 // events inside parent-node-capped shards (recompute partition and weight events)
 for(u32 cap:{12288u,16384u}){
  vector<u32> esz;u32 cur=0,cure=0;size_t ii=0;while(ii<pk.size()){size_t jj=ii+1;while(jj<pk.size()&&pk[jj].first==pk[ii].first)jj++;u32 gc=0,ge=0;for(size_t z=ii;z<jj;z++){if(outct0[pk[z].second])gc++;ge+=outct0[pk[z].second];}if(cur&&cur+gc>cap){esz.push_back(cure);cur=0;cure=0;}cur+=gc;cure+=ge;ii=jj;}if(cur)esz.push_back(cure);
  sort(esz.begin(),esz.end());double em=0;for(u32 x:esz)em+=x;em/=esz.size();cerr<<"eventsInsideNodeCap"<<cap<<" shards "<<esz.size()<<" meanEvents "<<em<<" p50 "<<esz[esz.size()/2]<<" p90 "<<esz[(esz.size()-1)*9/10]<<" maxEvents "<<esz.back()<<"\n";
 }
 // write event-weighted scan slice manifest cap32768
 string outdir="/tmp/e19scanprod/manifest_scan_events_parentkey_cap32768";filesystem::create_directories(outdir);
 const u32 CAP=32768;vector<u32> parentStates;parentStates.reserve(600000);
 vector<unsigned __int128> firstkeys;vector<u32> evcnts,nodecnts;
 u32 curn=0,cure=0;unsigned __int128 curfirst=0;size_t ii=0;
 while(ii<pk.size()){
  size_t jj=ii+1;while(jj<pk.size()&&pk[jj].first==pk[ii].first)jj++;
  u32 gc=0,ge=0;for(size_t z=ii;z<jj;z++){if(outct0[pk[z].second])gc++;ge+=outct0[pk[z].second];}
  Key bk=pk[ii].first;unsigned __int128 bv=((unsigned __int128)bk.hi<<64)|bk.lo;
  if(curn&&cure+ge>CAP){firstkeys.push_back(curfirst);evcnts.push_back(cure);nodecnts.push_back(curn);curn=0;cure=0;}
  if(!curn)curfirst=bv;
  curn+=gc;cure+=ge;ii=jj;
 }
 if(curn){firstkeys.push_back(curfirst);evcnts.push_back(cure);nodecnts.push_back(curn);}
 // write positive parent states sorted by key
 ofstream pf(outdir+"/parent_states_sorted_u32.bin",ios::binary);for(auto &x:pk)if(outct0[x.second])pf.write((char*)&x.second,4);
 // assignments by state: shard plus intrinsic key (positive parents get shard, others sentinel)
 vector<u32> shardOf(NS,0xffffffff);size_t psi=0;u32 shardid=0;curn=0;cure=0;
 // easier walk sorted groups again and assign by event cumulative key-complete logic mirroring above
 vector<u32> assignmentOrder;assignmentOrder.reserve(600000);
 ii=0;curn=0;cure=0;shardid=0;
 while(ii<pk.size()){
  size_t jj=ii+1;while(jj<pk.size()&&pk[jj].first==pk[ii].first)jj++;
  u32 gc=0,ge=0;for(size_t z=ii;z<jj;z++){if(outct0[pk[z].second])gc++;ge+=outct0[pk[z].second];}
  if(curn&&cure+ge>CAP){shardid++;curn=0;cure=0;}
  for(size_t z=ii;z<jj;z++)if(outct0[pk[z].second])shardOf[pk[z].second]=shardid;
  curn+=gc;cure+=ge;ii=jj;
 }
 ofstream af(outdir+"/assignments_by_state.bin",ios::binary);
 for(u32 st=0;st<NS;st++){u32 sh=shardOf[st],hi=ks[st].hi,pad=0;u64 lo=ks[st].lo;af.write((char*)&sh,4);af.write((char*)&hi,4);af.write((char*)&pad,4);af.write((char*)&lo,8);}
 ofstream shj(outdir+"/shards.jsonl");auto write128=[&](ostream&o,unsigned __int128 x){if(!x){o<<0;return;}string z;while(x){z.push_back('0'+x%10);x/=10;}reverse(z.begin(),z.end());o<<z;};
 unsigned __int128 rootb=((unsigned __int128)220<<64);
 for(size_t z=0;z<evcnts.size();z++){shj<<"{\"shard\":"<<z<<",\"kind\":\"scan_events_parentkey_modpoly3_keycomplete\",\"lo\":";write128(shj,z==0?0:firstkeys[z]);shj<<",\"hi\":";write128(shj,z+1<evcnts.size()?firstkeys[z+1]:rootb);shj<<",\"parent_node_count\":"<<nodecnts[z]<<",\"event_count\":"<<evcnts[z]<<",\"capacity_events\":"<<CAP<<",\"key_spec\":\"modpoly-r3-w64\"}\n";}
 ofstream sm(outdir+"/summary.json");sm<<"{\"schema\":\"erdos19-scan-events-parentkey-modpoly3-keycomplete-cap32768-v1\",\"shard_count\":"<<evcnts.size()<<",\"event_count\":12664768,\"cap_events\":16384,\"parent_states_sorted_u32\":\"parent_states_sorted_u32.bin\",\"assignments_by_state\":\"assignments_by_state.bin\"}\n";
 cerr<<"wrote scan event manifest shards "<<evcnts.size()<<"\n";
 return 0;
}
