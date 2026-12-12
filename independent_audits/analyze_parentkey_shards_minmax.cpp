#include <bits/stdc++.h>
using namespace std;using u64=unsigned long long;
struct Key{uint32_t hi;u64 lo;bool operator<(const Key&o)const{return hi<o.hi||(hi==o.hi&&lo<o.lo);}bool operator==(const Key&o)const{return hi==o.hi&&lo==o.lo;}};
static inline u64 vp(u64 x){return x*x+1234577ULL*x+891011ULL;}
static inline u64 ep(u64 x){return x*x+314159ULL*x+271828ULL;}
static inline u64 fv(u64 x){return x*x+161803ULL*x;}
static inline u64 fe(u64 x){return 3*(x*x)+891011ULL*x;}
Key modkey(const array<uint16_t,11>& ms,int K){
 int deg[13]={},incid[13][11],in[13]={},sz[11],ev[11][5];unsigned un=0;
 for(int i=0;i<K;i++){int m=ms[i];un|=m;sz[i]=__builtin_popcount(m);int z=0;for(int v=0;v<13;v++)if((m>>v)&1){deg[v]++;incid[v][in[v]++]=i;ev[i][z++]=v;}}
 u64 vc[13],ec[11],nv[13],ne[11];
 for(int v=0;v<13;v++){int n3=0,n4=0,n5=0;for(int j=0;j<in[v];j++){int z=sz[incid[v][j]];if(z==3)n3++;else if(z==4)n4++;else if(z==5)n5++;}vc[v]=deg[v]+12*n3+144*n4+1728*n5;}
 for(int i=0;i<K;i++)ec[i]=sz[i];
 for(int r=0;r<2;r++){
  for(int v=0;v<13;v++){u64 h=vc[v];for(int j=0;j<in[v];j++)h+=vp(ec[incid[v][j]]);nv[v]=h;}
  for(int i=0;i<K;i++){u64 h=ec[i];for(int j=0;j<sz[i];j++)h+=ep(vc[ev[i][j]]);ne[i]=h;}
  memcpy(vc,nv,sizeof vc);memcpy(ec,ne,sizeof ec);
 }
 int supp=__builtin_popcount(un);u64 low=K+13ULL*supp;for(int v=0;v<13;v++)low+=fv(vc[v]);for(int i=0;i<K;i++)low+=fe(ec[i]);
 return {(uint32_t)(supp*16+K),low};
}
int main(){
 const int NS=7256376;
 ifstream ef("/tmp/sicm0001_edges.bin",ios::binary);vector<unsigned char>e((istreambuf_iterator<char>(ef)),{});size_t ne=e.size()/24;
 vector<uint32_t> par(NS,0);vector<uint16_t> defcand(NS,0);
 for(size_t z=0;z<ne;z++){auto p=e.data()+z*24;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);uint16_t ca;memcpy(&ca,p+8,2);if(p[10]==0){par[cid]=pid;defcand[cid]=ca;}}
 vector<array<uint16_t,11>> rows(NS);vector<uint8_t> kk(NS,0);rows[0].fill(0);
 for(int cid=1;cid<NS;cid++){int p=par[cid];rows[cid].fill(0);kk[cid]=kk[p]+1;for(int i=0;i<kk[p];i++)rows[cid][i]=rows[p][i];rows[cid][kk[p]]=defcand[cid];sort(rows[cid].begin(),rows[cid].begin()+kk[cid]);}
 vector<Key> pkey(NS);for(int i=0;i<NS;i++)pkey[i]=modkey(rows[i],kk[i]);
 vector<char> istarget(NS,0);size_t tr=0;
 ifstream f("/tmp/target_rows_sicm0001.bin",ios::binary);
 while(1){uint32_t gi,ord;unsigned char kk2,res;f.read((char*)&gi,4);f.read((char*)&ord,4);f.read((char*)&kk2,1);f.read((char*)&res,1);if(!f)break;int K=kk2;uint16_t ms[11];f.read((char*)ms,2*K);if(gi<NS){istarget[gi]=1;tr++;}}
 vector<pair<uint32_t,uint32_t>> edges;edges.reserve(11000000);
 for(size_t z=0;z<ne;z++){auto p=e.data()+z*24;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);if(cid<NS&&istarget[cid])edges.push_back({cid,pid});}
 sort(edges.begin(),edges.end());size_t wr=0;for(size_t i=0;i<edges.size();i++)if(i==0||edges[i]!=edges[i-1])edges[wr++]=edges[i];edges.resize(wr);
 map<Key,uint32_t> keymap;vector<vector<Key>> childkeys(tr);size_t pos=0,ci=0;double meankey=0;
 while(pos<edges.size()){
  uint32_t child=edges[pos].first;vector<Key> ks;
  while(pos<edges.size()&&edges[pos].first==child){
   Key k=pkey[edges[pos].second];bool seen=false;for(auto&q:ks)if(q==k){seen=true;break;}
   if(!seen){ks.push_back(k);keymap[k]++;}
   pos++;
  }
  meankey+=ks.size();childkeys[ci++]=move(ks);
 }
 cerr<<"target "<<tr<<" distinctParentKey mean "<<meankey/tr<<" keys "<<keymap.size()<<"\n";
 vector<pair<Key,uint32_t>> kv(keymap.begin(),keymap.end()); // already sorted
 vector<uint32_t> inc;for(auto&x:kv)inc.push_back(x.second);sort(inc.begin(),inc.end());double mi=0;for(auto x:inc)mi+=x;mi/=inc.size();
 auto pct=[&](double q){return inc[(size_t)((inc.size()-1)*q)];};
 cerr<<"incidence mean "<<mi<<" p50 "<<pct(.5)<<" p90 "<<pct(.9)<<" p99 "<<pct(.99)<<" max "<<inc.back()<<"\n";
 for(int cap:{2048,4096,6144,8192}){
  map<Key,int> ksh;int sh=0,cnt=0,overs=0;vector<int> sizes;
  for(auto&[k,c]:kv){
   if(cnt&&(cnt+(int)c>cap)){sizes.push_back(cnt);sh++;cnt=0;}
   if((int)c>cap)overs++;
   ksh[k]=sh;cnt+=c;
  }
  sizes.push_back(cnt);int nsh=sh+1;
  // count distinct shard multiplicity per terminal row
  double meanmult=0;size_t maxmult=0;array<size_t,16> mh{};uint64_t totalcopy=0;
  for(auto&ks:childkeys){set<int> ss;for(auto&k:ks)ss.insert(ksh[k]);meanmult+=ss.size();maxmult=max(maxmult,ss.size());mh[min(ss.size(),(size_t)15)]++;totalcopy+=ss.size();}
  vector<int> ssz=sizes;sort(ssz.begin(),ssz.end());
  cerr<<"cap "<<cap<<" shards "<<nsh<<" oversizeKeys "<<overs<<" size p50 "<<ssz[ssz.size()/2]<<" p90 "<<ssz[(ssz.size()-1)*9/10]<<" max "<<ssz.back()<<" copyMean "<<meanmult/tr<<" maxCopy "<<maxmult<<" totalCopies "<<totalcopy<<"\n";
  cerr<<" copyhist";for(int i=1;i<16;i++)if(mh[i])cerr<<" "<<i<<":"<<mh[i];cerr<<"\n";
 }

 // Minimum/maximum parent-key assignment: exactly one copy per terminal row.
 for(int useMax=0;useMax<2;useMax++){
  map<Key,uint32_t> assign;
  for(auto&ks:childkeys){Key k=ks[0];for(auto&q:ks){if(useMax?(k<q):(q<k))k=q;}assign[k]++;}
  vector<pair<Key,uint32_t>> av(assign.begin(),assign.end());vector<uint32_t> ai;for(auto&x:av)ai.push_back(x.second);sort(ai.begin(),ai.end());
  cerr<<(useMax?"max":"min")<<"keys assigned distinct "<<av.size()<<" rowIncidence mean "<<(double)tr/av.size()<<" p50 "<<ai[ai.size()/2]<<" p90 "<<ai[(ai.size()-1)*9/10]<<" p99 "<<ai[(ai.size()-1)*99/100]<<" max "<<ai.back()<<"\n";
  for(int cap:{4096,6144}){int sh=0,cnt=0,overs=0;vector<int> sizes;for(auto&[k,c]:av){if(cnt&&(cnt+(int)c>cap)){sizes.push_back(cnt);sh++;cnt=0;}if((int)c>cap)overs++;cnt+=c;}sizes.push_back(cnt);sort(sizes.begin(),sizes.end());cerr<<(useMax?"max":"min")<<" cap "<<cap<<" shards "<<sh+1<<" oversizeKeys "<<overs<<" size p50 "<<sizes[sizes.size()/2]<<" max "<<sizes.back()<<"\n";}
 }
}
