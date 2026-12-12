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
 // generate recursive-minimum closure shard evidence
 vector<u32> stamp(NS,0xffffffff),slot(NS,0xffffffff);u32 tick=0;vector<u32> cnts,t0,t1,t2;u64 sumnodes=0,totalbytes=0;vector<vector<u32>> allnodes(segs.size());
 string outdir=base+"/hybrid_evidence_v3";filesystem::create_directories(outdir);ofstream index(outdir+"/index.jsonl");
 for(auto sg:segs){tick++;vector<u32> nodes;vector<char> seed(NS,0);for(u32 z=0;z<sg.rc;z++)seed[rowstate[ord[sg.off+z]]]=1;
  for(u32 z=0;z<sg.rc;z++){u32 ch=rowstate[ord[sg.off+z]];if(stamp[ch]!=tick){stamp[ch]=tick;nodes.push_back(ch);}u32 x=minp[ch];while(true){if(stamp[x]!=tick){stamp[x]=tick;nodes.push_back(x);}if(x==0)break;x=par[x];}}
  sort(nodes.begin(),nodes.end());allnodes[sg.shard]=nodes;if(nodes.size()>65535){cerr<<"slot overflow\n";return 1;}for(u32 i=0;i<nodes.size();i++)slot[nodes[i]]=i;
  u32 c0=0,c1=0,c2=0;for(u32 x:nodes)if(x!=0){uint8_t tt=seed[x]?mint[x]:0;if(tt==0)c0++;else if(tt==1)c1++;else c2++;}
  string path=outdir+"/shard"+to_string(sg.shard)+".mpebin";ofstream out(path,ios::binary);unsigned char hdr[96]={};memcpy(hdr,"E19SHMPC0001",12);auto w32=[&](int at,u32 x){memcpy(hdr+at,&x,4);};w32(12,1);w32(16,24);w32(20,(u32)nodes.size());w32(24,sg.rc);w32(28,sg.shard);w32(32,sg.support);put128le(hdr+40,sg.lo);put128le(hdr+56,sg.hi);out.write((char*)hdr,96);
  for(u32 st:nodes){unsigned char r[24]={};memcpy(r,&st,4);bool usemin=st!=0&&seed[st];u32 p=st==0?0:(usemin?minp[st]:par[st]);memcpy(r+4,&p,4);uint16_t ca=st==0?0:(usemin?mincand[st]:defcand[st]);memcpy(r+8,&ca,2);r[10]=kk[st];uint8_t et=st==0?0:(usemin?mint[st]:0);r[11]=(uint8_t)(et+(istarget[st]?4:0));uint16_t ps=st==0?65535:(uint16_t)slot[p];memcpy(r+12,&ps,2);u64 pm=st==0?0:(usemin?minperm[st]:0);memcpy(r+16,&pm,8);out.write((char*)r,24);}
  vector<u32> ts;ts.reserve(sg.rc);for(u32 z=0;z<sg.rc;z++)ts.push_back(slot[rowstate[ord[sg.off+z]]]);
  out.write((char*)ts.data(),4*ts.size());
  u64 bytes=96+24ull*nodes.size()+4ull*ts.size();totalbytes+=bytes;sumnodes+=nodes.size();cnts.push_back(nodes.size());t0.push_back(c0);t1.push_back(c1);t2.push_back(c2);
  index<<"{\"shard\":"<<sg.shard<<",\"path\":\"shard"<<sg.shard<<".mpebin\",\"nodes\":"<<nodes.size()<<",\"targets\":"<<sg.rc<<",\"type0\":"<<c0<<",\"type1\":"<<c1<<",\"type2\":"<<c2<<",\"bytes\":"<<bytes<<"}\n";
 }
 index.close();ofstream sm(outdir+"/summary.json");sm<<"{\"schema\":\"erdos19-hybrid-minparent-type0-evidence-v3\",\"shards\":"<<segs.size()<<",\"total_bytes\":"<<totalbytes<<",\"format\":\"96-byte header; node records 24 bytes; target slots u32\"}\n";
 auto stats=[&](vector<u32>&v,string nm){sort(v.begin(),v.end());double mean=0;for(auto x:v)mean+=x;mean/=v.size();cerr<<nm<<" mean "<<mean<<" p50 "<<v[v.size()/2]<<" p90 "<<v[(v.size()-1)*9/10]<<" p99 "<<v[(v.size()-1)*99/100]<<" max "<<v.back()<<"\n";};
 cerr<<"shards "<<segs.size()<<" sumnodes "<<sumnodes<<" totalbytes "<<totalbytes<<"\n";stats(cnts,"recursiveMinParentClosureNodes");stats(t0,"distinctType0Edges");stats(t1,"distinctType1Edges");stats(t2,"distinctType2Edges");
 // exact keyed positive-closure audit: for each scan edge parent p, find parent-key shard and test child membership there
 vector<vector<unsigned char>> bits(segs.size());
 for(size_t si=0;si<segs.size();si++){bits[si].assign(NS/8+1,0);for(u32 x:allnodes[si])bits[si][x/8]|=1<<(x%8);}
 vector<Seg> sorted=segs;sort(sorted.begin(),sorted.end(),[](auto&a,auto&b){return a.lo<b.lo;});
 u64 checked=0,missing=0,parentmissing=0,parentnotcat=0,present=0,distinctmiss=0;vector<unsigned char> missseen(NS/8+1,0);
 unordered_map<u32,u64> byshard;
 for(auto&e:es){
  Key kk2=ks[e.p];unsigned __int128 kv=((unsigned __int128)kk2.hi<<64)|kk2.lo;
  int loi=0,hii=(int)sorted.size();while(loi<hii){int md=(loi+hii)/2;if(sorted[md].lo<=kv)loi=md+1;else hii=md;}
  if(loi==0){parentmissing++;continue;}auto sg=sorted[loi-1];if(!(sg.lo<=kv&&kv<sg.hi)){parentmissing++;continue;}checked++;
  if(!((bits[sg.shard][e.p/8]>>(e.p%8))&1)){parentnotcat++;continue;}present++;
  if(!((bits[sg.shard][e.ch/8]>>(e.ch%8))&1)){missing++;byshard[sg.shard]++;if(!((missseen[e.ch/8]>>(e.ch%8))&1)){missseen[e.ch/8]|=1<<(e.ch%8);distinctmiss++;}}
 }
 u64 maxmiss=0;int worst=-1;for(auto x:byshard)if(x.second>maxmiss){maxmiss=x.second;worst=x.first;}
 cerr<<"keyedPositiveClosure checked "<<checked<<" missingChildEdges "<<missing<<" distinctMissingChildren "<<distinctmiss<<" parentKeyOutside "<<parentmissing<<" parentNotInCatalog "<<parentnotcat<<" parentPresentEdges "<<present<<" worstShard "<<worst<<" worstMissing "<<maxmiss<<"\n";
 // forward closure required by the key-conditioned scan conjunct: expand only present nodes whose own key lies in the shard interval
 vector<u32> outct(NS,0);for(auto&e:es)outct[e.p]++;vector<u32> ooff(NS+1,0);for(u32 i=0;i<NS;i++)ooff[i+1]=ooff[i]+outct[i];vector<u32> cur2(ooff.begin(),ooff.end());vector<u32> outch(ne);for(auto&e:es)outch[cur2[e.p]++]=e.ch;
 vector<u32> fsizes;u64 fsum=0,fmax=0;
 for(auto sg:segs){
  vector<unsigned char> inb(NS/8+1,0);vector<u32> q;for(u32 x:allnodes[sg.shard]){inb[x/8]|=1<<(x%8);Key kx=ks[x];unsigned __int128 kv=((unsigned __int128)kx.hi<<64)|kx.lo;if(sg.lo<=kv&&kv<sg.hi)q.push_back(x);}
  size_t qh=0;u64 added=0;
  while(qh<q.size()){
   u32 x=q[qh++];
   for(u32 z=ooff[x];z<ooff[x+1];z++){u32 c=outch[z];if((inb[c/8]>>(c%8))&1)continue;inb[c/8]|=1<<(c%8);added++;Key kc=ks[c];unsigned __int128 cv=((unsigned __int128)kc.hi<<64)|kc.lo;if(sg.lo<=cv&&cv<sg.hi)q.push_back(c);}
  }
  u64 total=allnodes[sg.shard].size()+added;fsizes.push_back((u32)total);fsum+=total;fmax=max(fmax,total);
 }
 sort(fsizes.begin(),fsizes.end());double fm=0;for(u32 x:fsizes)fm+=x;fm/=fsizes.size();
 cerr<<"forwardClosedCatalog nodes mean "<<fm<<" p50 "<<fsizes[fsizes.size()/2]<<" p90 "<<fsizes[(fsizes.size()-1)*9/10]<<" p99 "<<fsizes[(fsizes.size()-1)*99/100]<<" max "<<fsizes.back()<<" sum "<<fsum<<"\n";
}
