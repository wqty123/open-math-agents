#include <bits/stdc++.h>
using namespace std;using u32=uint32_t;using u64=unsigned long long;
struct Key{u32 hi;u64 lo;bool operator<(Key const&o)const{return tie(hi,lo)<tie(o.hi,o.lo);}};
static inline u64 vp(u64 x){return x*x+1234577ULL*x+891011ULL;}static inline u64 ep(u64 x){return x*x+314159ULL*x+271828ULL;}static inline u64 fvp(u64 x){return x*x+161803ULL*x;}static inline u64 fep(u64 x){return 3ULL*x*x+891011ULL*x;}
static inline Key key3(int K,const uint16_t*ms){int deg[13]={},inc[13][11],in[13]={},esz[11],ev[11][5];unsigned un=0;for(int i=0;i<K;i++){int m=ms[i];un|=m;esz[i]=__builtin_popcount((unsigned)m);int z=0;for(int v=0;v<13;v++)if((m>>v)&1){deg[v]++;inc[v][in[v]++]=i;ev[i][z++]=v;}}u64 vc[13],ec[11],nv[13],ne[11];for(int v=0;v<13;v++){int c3=0,c4=0,c5=0;for(int j=0;j<in[v];j++){int q=esz[inc[v][j]];if(q==3)c3++;else if(q==4)c4++;else if(q==5)c5++;}vc[v]=deg[v]+12ULL*c3+144ULL*c4+1728ULL*c5;}for(int i=0;i<K;i++)ec[i]=esz[i];for(int round=0;round<3;round++){for(int v=0;v<13;v++){u64 h=vc[v];for(int j=0;j<in[v];j++)h+=vp(ec[inc[v][j]]);nv[v]=h;}for(int i=0;i<K;i++){u64 h=ec[i];for(int j=0;j<esz[i];j++)h+=ep(vc[ev[i][j]]);ne[i]=h;}memcpy(vc,nv,sizeof vc);memcpy(ec,ne,sizeof ec);}int supp=__builtin_popcount(un);u64 low=(u64)K+13ULL*supp;for(int v=0;v<13;v++)low+=fvp(vc[v]);for(int i=0;i<K;i++)low+=fep(ec[i]);return{(u32)(supp*16+K),low};}
int main(){
 const u32 NS=7256376;ifstream ef("/tmp/e19scanprod/sicm0001_edges_v1.bin",ios::binary);vector<unsigned char>eb((istreambuf_iterator<char>(ef)),{});size_t ne=(eb.size()-96)/24;
 struct E{u32 p,c;uint16_t cand;uint8_t typ;u64 perm;};vector<E> es(ne);vector<u32>par(NS);vector<uint16_t>ca(NS);
 for(size_t z=0;z<ne;z++){auto q=eb.data()+96+z*24;memcpy(&es[z].p,q,4);memcpy(&es[z].c,q+4,4);memcpy(&es[z].cand,q+8,2);es[z].typ=q[10];memcpy(&es[z].perm,q+16,8);if(es[z].typ==0){par[es[z].c]=es[z].p;ca[es[z].c]=es[z].cand;}}
 vector<array<uint16_t,11>> rows(NS);vector<uint8_t>kk(NS);rows[0].fill(0);for(u32 c=1;c<NS;c++){u32 p=par[c];rows[c].fill(0);kk[c]=kk[p]+1;for(int i=0;i<kk[p];i++)rows[c][i]=rows[p][i];rows[c][kk[p]]=ca[c];sort(rows[c].begin(),rows[c].begin()+kk[c]);}
 vector<Key> ks(NS);for(u32 i=0;i<NS;i++)ks[i]=key3(kk[i],rows[i].data());cerr<<"base built\n";
 vector<u32> targets;ifstream rf("/tmp/target_rows_sicm0001.bin",ios::binary);while(1){u32 gi,ord;unsigned char k0,res;rf.read((char*)&gi,4);rf.read((char*)&ord,4);rf.read((char*)&k0,1);rf.read((char*)&res,1);if(!rf)break;rf.seekg(2*k0,ios::cur);targets.push_back(gi);}vector<char>ist(NS);for(u32 x:targets)ist[x]=1;
 vector<u32> minp(NS,0xffffffff);vector<uint8_t>mint(NS);for(auto&e:es)if(ist[e.c]){if(minp[e.c]==0xffffffff||ks[e.p]<ks[minp[e.c]]){minp[e.c]=e.p;mint[e.c]=e.typ;}}
 cerr<<"minp built\n";
 // ordinals sorted by key
 string base="/tmp/e19scanprod/manifest_cap4096";ifstream ofb(base+"/ordinals_u32.bin",ios::binary);vector<u32>ord(targets.size());ofb.read((char*)ord.data(),4*ord.size());
 // actual nodes per current shard
 vector<int> actual;for(auto&x:filesystem::directory_iterator(base+"/hybrid_evidence_v3"))if(x.path().extension()==".mpebin")actual.push_back(0); // placeholder
 map<int,int> act;string line;ifstream ix(base+"/hybrid_evidence_v3/index.jsonl");while(getline(ix,line)){auto a=line.find("\"shard\":")+8;auto b=line.find(",\"path\"");auto c=line.find("\"nodes\":")+8;auto d=line.find(",\"targets\"");act[stoi(line.substr(a,b-a))]=stoi(line.substr(c,d-c));}
 vector<double> ratio;vector<pair<int,int>> pairs;
 for(auto&[sh,n]:act){long long cs=0;int rc=0; // offsets derive sorted by shard assuming contiguous; parse index not enough; use file header rc/off unavailable in bin header only rc no off. use shards json
 }
 // simpler correlation aggregated global: output additive cost quantiles per ordinal position in current shard boundaries read shards.jsonl
 struct Seg{int sh,off,rc;};vector<Seg> segs;ifstream mf(base+"/shards.jsonl");while(getline(mf,line)){auto get=[&](string key)->int{auto p=line.find(key)+key.size();return stoi(line.substr(p));};segs.push_back({get("\"shard\":"),get("\"ordinal_offset\":"),get("\"row_count\":")});}
 long long total0=0,total8=0;vector<int> ratios0,ratios8;vector<int> nodesv;
 for(auto sg:segs){long long c0=0,c8=0;for(int z=0;z<sg.rc;z++){u32 st=targets[ord[sg.off+z]];int basecost=kk[minp[st]]+2;c0+=basecost;c8+=basecost+(mint[st]==2?8:0);}int an=act[sg.sh];nodesv.push_back(an);ratios0.push_back((int)lround(100.0*an/max(1.0,(double)c0)));ratios8.push_back((int)lround(100.0*an/max(1.0,(double)c8)));total0+=c0;total8+=c8;if(sg.sh<5)cerr<<"sample shard"<<sg.sh<<" actual"<<an<<" addcost"<<c0<<" ratio"<<(double)an/c0<<"\n";}
 auto stat=[&](vector<int>&v,string nm){sort(v.begin(),v.end());double mean=0;for(int x:v)mean+=x;mean/=v.size();cerr<<nm<<" mean "<<mean<<" p10 "<<v[v.size()/10]<<" p50 "<<v[v.size()/2]<<" p90 "<<v[v.size()*9/10]<<" max "<<v.back()<<"\n";};
 stat(ratios0,"actual/additive depth cost percent");stat(ratios8,"actual/(depth+type2*8) percent");stat(nodesv,"actual nodes");
 cerr<<"total additive "<<total0<<" plus8 "<<total8<<"\n";
 // Exact sequential closure-aware greedy simulation on key-sorted ordinals.
 auto keyOfRow=[&](u32 st){return ks[minp[st]];};
 auto simulate=[&](int budget,int maxrows,string nm){
  vector<u32> stamp(NS,0);u32 tick=1;vector<int> shardnodes,shardrows,shardt2;long long totalnodes=0;
  int curn=0,curr=0,curt2=0,shards=0;
  size_t zpos=0;
  while(zpos<ord.size()){
   size_t zend=zpos+1;Key kk0=keyOfRow(targets[ord[zpos]]);
   while(zend<ord.size()&&(keyOfRow(targets[ord[zend]]).hi==kk0.hi&&keyOfRow(targets[ord[zend]]).lo==kk0.lo))zend++;
   vector<u32> ns;int groupt2=0;
   for(size_t q=zpos;q<zend;q++){
    u32 st=targets[ord[q]];ns.push_back(st);if(mint[st]==2)groupt2++;
    u32 x=minp[st];while(true){ns.push_back(x);if(x==0)break;x=par[x];}
   }
   sort(ns.begin(),ns.end());ns.erase(unique(ns.begin(),ns.end()),ns.end());
   int marg=0;for(u32 x:ns)if(stamp[x]!=tick)marg++;
   int gr=(int)(zend-zpos);
   if(curn>0&&(curn+marg>budget||curr+gr>maxrows)){
    shardnodes.push_back(curn);shardrows.push_back(curr);shardt2.push_back(curt2);totalnodes+=curn;shards++;
    tick++;curn=0;curr=0;curt2=0;
    marg=0;for(u32 x:ns)if(stamp[x]!=tick)marg++;
   }
   for(u32 x:ns)stamp[x]=tick;
   curn+=marg;curr+=gr;curt2+=groupt2;
   zpos=zend;
  }
  if(curr){shardnodes.push_back(curn);shardrows.push_back(curr);shardt2.push_back(curt2);totalnodes+=curn;shards++;}
  auto st2=[&](vector<int>&v){sort(v.begin(),v.end());double mean=0;for(int x:v)mean+=x;mean/=v.size();return string(" mean")+to_string(mean)+" p50 "+to_string(v[v.size()/2])+" p90 "+to_string(v[v.size()*9/10])+" p99 "+to_string(v[v.size()*99/100])+" max "+to_string(v.back());};
  cerr<<nm<<" budget"<<budget<<" shards"<<shards<<" totalnodes"<<totalnodes<<" nodes"<<st2(shardnodes)<<" rows"<<st2(shardrows)<<" type2"<<st2(shardt2)<<"\n";
 };
 simulate(4000,4096,"greedyExact");
 simulate(5000,4096,"greedyExact");
 simulate(6000,4096,"greedyExact");
 simulate(8000,4096,"greedyExact");

 // Emit support-segmented closure-aware budget-6000 cut points as TSV.
 {
  int budget=6000,maxrows=4096;vector<u32> stamp(NS,0);u32 tick=0;int shardIdx=0;
  auto dec128=[&](u32 hi,u64 lo){unsigned __int128 x=((unsigned __int128)hi<<64)|lo;if(!x)return string("0");string s;while(x){s.push_back('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;};
  auto decRaw=[&](unsigned __int128 x){if(!x)return string("0");string s;while(x){s.push_back('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;};
  ofstream cuts("/tmp/closure6000_cuts_segmented.tsv");cuts<<"shard\tordinal_offset\trow_count\tlo\thi\tnodes\ttype2\n";
  vector<pair<size_t,size_t>> segments={{0,1123151},{1123151,ord.size()}};
  unsigned __int128 top=((unsigned __int128)220<<64);
  for(auto seg:segments){
   tick++;int curn=0,curr=0,curt2=0;size_t shardStart=seg.first;Key shardLo=keyOfRow(targets[ord[seg.first]]);
   size_t zpos=seg.first;
   while(zpos<seg.second){
    size_t zend=zpos+1;Key kk0=keyOfRow(targets[ord[zpos]]);
    while(zend<seg.second&&(keyOfRow(targets[ord[zend]]).hi==kk0.hi&&keyOfRow(targets[ord[zend]]).lo==kk0.lo))zend++;
    vector<u32> ns;int groupt2=0;
    for(size_t q=zpos;q<zend;q++){u32 st=targets[ord[q]];ns.push_back(st);if(mint[st]==2)groupt2++;u32 x=minp[st];while(true){ns.push_back(x);if(x==0)break;x=par[x];}}
    sort(ns.begin(),ns.end());ns.erase(unique(ns.begin(),ns.end()),ns.end());
    int marg=0;for(u32 x:ns)if(stamp[x]!=tick)marg++;
    int gr=(int)(zend-zpos);
    if(curn>0&&(curn+marg>budget||curr+gr>maxrows)){
     cuts<<shardIdx<<'\t'<<shardStart<<'\t'<<curr<<'\t'<<dec128(shardLo.hi,shardLo.lo)<<'\t'<<dec128(kk0.hi,kk0.lo)<<'\t'<<curn<<'\t'<<curt2<<'\n';
     shardIdx++;shardStart=zpos;shardLo=kk0;tick++;curn=0;curr=0;curt2=0;marg=0;for(u32 x:ns)if(stamp[x]!=tick)marg++;
    }
    for(u32 x:ns)stamp[x]=tick;curn+=marg;curr+=gr;curt2+=groupt2;zpos=zend;
   }
   if(curr){
    cuts<<shardIdx<<'\t'<<shardStart<<'\t'<<curr<<'\t'<<dec128(shardLo.hi,shardLo.lo)<<'\t'<<decRaw(top)<<'\t'<<curn<<'\t'<<curt2<<'\n';shardIdx++;
   }
  }
  cerr<<"emitted /tmp/closure6000_cuts_segmented.tsv shards "<<shardIdx<<"\n";
 }

}
