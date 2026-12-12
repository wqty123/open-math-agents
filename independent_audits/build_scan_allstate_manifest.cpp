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
 // count all-state minimum-parent-key assignments into existing key intervals
 vector<u32> allcnt(segs.size(),0),densecnt(segs.size(),0);u64 unassigned=0;
 for(u32 st=1;st<NS;st++){
  Key mk=ks[minp[st]];unsigned __int128 kv=((unsigned __int128)mk.hi<<64)|mk.lo;bool hit=false;
  for(size_t si=0;si<segs.size();si++)if(segs[si].lo<=kv&&kv<segs[si].hi){allcnt[si]++;hit=true;if(istarget[st])densecnt[si]++;break;}
  if(!hit)unassigned++;
 }
 vector<u32> ac=allcnt;sort(ac.begin(),ac.end());double am=0;for(u32 x:allcnt)am+=x;am/=allcnt.size();
 u64 extra=0,maxextra=0;int worst=0;for(size_t i=0;i<segs.size();i++){u64 ex=allcnt[i]-densecnt[i];extra+=ex;if(ex>maxextra){maxextra=ex;worst=i;}}
 cerr<<"allstate assigned "<<NS-1-unassigned<<" unassigned "<<unassigned<<" shardNodes mean "<<am<<" min "<<ac.front()<<" p50 "<<ac[ac.size()/2]<<" p90 "<<ac[(ac.size()-1)*9/10]<<" p99 "<<ac[(ac.size()-1)*99/100]<<" max "<<ac.back()<<" nontargetExtra "<<extra<<" maxExtraShard "<<worst<<" maxExtra "<<maxextra<<"\n";
 // independent greedy key-complete partition of all nonroot scan states by minimum-parent key
 struct SK{Key k;u32 st;bool operator<(SK const&o)const{return tie(k.hi,k.lo,st)<tie(o.k.hi,o.k.lo,o.st);}};
 vector<SK> sk;sk.reserve(NS-1);for(u32 st=1;st<NS;st++)sk.push_back({ks[minp[st]],st});sort(sk.begin(),sk.end());
 vector<u32> gsizes;u32 curcnt=0,groupmax=0;size_t ii=0;while(ii<sk.size()){size_t jj=ii+1;while(jj<sk.size()&&sk[jj].k==sk[ii].k)jj++;u32 gc=jj-ii;groupmax=max(groupmax,gc);if(curcnt&&curcnt+gc>12288){gsizes.push_back(curcnt);curcnt=0;}curcnt+=gc;ii=jj;}if(curcnt)gsizes.push_back(curcnt);
 sort(gsizes.begin(),gsizes.end());double gm=0;for(u32 x:gsizes)gm+=x;gm/=gsizes.size();
 cerr<<"greedyAllstateCap12288 shards "<<gsizes.size()<<" mean "<<gm<<" min "<<gsizes.front()<<" p50 "<<gsizes[gsizes.size()/2]<<" p90 "<<gsizes[(gsizes.size()-1)*9/10]<<" max "<<gsizes.back()<<" maxSingleKeyGroup "<<groupmax<<"\n";
 // write independent all-state scan coverage manifest
 string outdir="/tmp/e19scanprod/manifest_scan_allstate_cap12288";filesystem::create_directories(outdir);
 vector<u32> shardOfState(NS,0xffffffff),ordState;ordState.reserve(sk.size());
 vector<unsigned __int128> bounds;vector<u32> scounts;size_t posi=0;
 while(posi<sk.size()){
  size_t start=posi;u32 cnt=0;
  while(posi<sk.size()){
   size_t ge=posi+1;while(ge<sk.size()&&sk[ge].k==sk[posi].k)ge++;u32 gc=ge-posi;
   if(cnt&&cnt+gc>12288)break;
   cnt+=gc;posi=ge;
  }
  scounts.push_back(cnt);
  Key bk=sk[start].k;bounds.push_back(((unsigned __int128)bk.hi<<64)|bk.lo);
  for(size_t z=start;z<posi;z++)shardOfState[sk[z].st]=scounts.size()-1;
 }
 unsigned __int128 rootb=((unsigned __int128)220<<64);
 vector<u32> countsactual(scounts.size(),0);
 // write sorted state ordinals
 ofstream sf(outdir+"/states_sorted_u32.bin",ios::binary);
 for(auto &x:sk){sf.write((char*)&x.st,4);ordState.push_back(x.st);}
 // state-id-order assignments: shard u32, keyhi u32, pad u32, keylo u64 (20 bytes)
 ofstream af(outdir+"/assignments_by_state.bin",ios::binary);
 for(u32 st=0;st<NS;st++){
  u32 sh=st==0?0xffffffff:shardOfState[st];u32 hi=st==0?0xffffffff:ks[minp[st]].hi;u32 pad=0;u64 lo=st==0?~0ULL:ks[minp[st]].lo;
  af.write((char*)&sh,4);af.write((char*)&hi,4);af.write((char*)&pad,4);af.write((char*)&lo,8);
 }
 ofstream shj(outdir+"/shards.jsonl");
 for(size_t si=0;si<scounts.size();si++){
  unsigned __int128 lo=si==0?0:bounds[si];
  unsigned __int128 hi=si+1<scounts.size()?bounds[si+1]:rootb;
  // count actual contiguous block
  shj<<"{\"shard\":"<<si<<",\"kind\":\"scan_allstate_minparent_modpoly3_keycomplete\",\"lo\":";
  // print decimal 128
  auto pr128=[&](unsigned __int128 x){if(!x){shj<<0;return;}string s;while(x){s.push_back('0'+x%10);x/=10;}reverse(s.begin(),s.end());shj<<s;};
  pr128(lo);shj<<",\"hi\":";pr128(hi);shj<<",\"state_count\":"<<scounts[si]<<",\"capacity\":12288,\"key_spec\":\"modpoly-r3-w64\"}\n";

 }
 ofstream sm(outdir+"/summary.json");sm<<"{\"schema\":\"erdos19-scan-allstate-minparent-modpoly3-keycomplete-cap12288-v1\",\"state_count\":"<<sk.size()<<",\"shard_count\":"<<scounts.size()<<",\"cap\":12288,\"root_excluded\":true,\"states_sorted_u32\":\"states_sorted_u32.bin\",\"assignments_by_state\":\"assignments_by_state.bin\"}\n";

 cerr<<"wrote scan allstate manifest "<<outdir<<" shards "<<scounts.size()<<"\n";
 return 0;
}
