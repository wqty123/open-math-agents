#include <bits/stdc++.h>
using namespace std;using u32=uint32_t;using u64=unsigned long long;
struct Key{u32 hi;u64 lo;bool operator<(Key const&o)const{return tie(hi,lo)<tie(o.hi,o.lo);}bool operator==(Key const&o)const{return hi==o.hi&&lo==o.lo;}};
static inline u64 mixcheap(u64 x,u64 c){u64 y=(x+c)&0xffffULL;u64 z=y^(y>>7);u64 w=(z+(z<<3)+31159ULL)&0xffffULL;return w^(w>>5);}
static inline Key keyx(int K,const uint16_t*ms){
 int deg[13]={},inc[13][11],in[13]={},esz[11],ev[11][5];unsigned un=0;
 for(int i=0;i<K;i++){int m=ms[i];un|=m;esz[i]=__builtin_popcount((unsigned)m);int z=0;for(int v=0;v<13;v++)if((m>>v)&1){deg[v]++;inc[v][in[v]++]=i;ev[i][z++]=v;}}
 u64 vc[13],ec[11],nv[13],ne[11];
 for(int v=0;v<13;v++){int c3=0,c4=0,c5=0;for(int j=0;j<in[v];j++){int q=esz[inc[v][j]];if(q==3)c3++;else if(q==4)c4++;else if(q==5)c5++;}vc[v]=deg[v]+12ULL*c3+144ULL*c4+1728ULL*c5;}
 for(int i=0;i<K;i++)ec[i]=esz[i];
 for(int round=0;round<4;round++){
  for(int v=0;v<13;v++){u64 h=vc[v];for(int j=0;j<in[v];j++)h+=mixcheap(ec[inc[v][j]],1234577ULL);nv[v]=h&0xffffULL;}
  for(int i=0;i<K;i++){u64 h=ec[i];for(int j=0;j<esz[i];j++)h+=mixcheap(vc[ev[i][j]],314159ULL);ne[i]=h&0xffffULL;}
  memcpy(vc,nv,sizeof vc);memcpy(ec,ne,sizeof ec);
 }
 int supp=__builtin_popcount(un);u64 low=(u64)K+13ULL*supp;
 for(int v=0;v<13;v++)low+=mixcheap(vc[v],161803ULL);
 for(int i=0;i<K;i++)low+=mixcheap(ec[i],891011ULL)+3ULL*ec[i];
 return{(u32)(supp*16+K),low&0xffffULL};
}
int main(){
 const u32 NS=7256376;ifstream ef("/tmp/e19scanprod/sicm0001_edges_v1.bin",ios::binary);vector<unsigned char>eb((istreambuf_iterator<char>(ef)),{});size_t ne=(eb.size()-96)/24;
 struct E{u32 p,c;uint16_t cand;uint8_t typ;u64 perm;};vector<E> es(ne);vector<u32>par(NS);vector<uint16_t>ca(NS);
 for(size_t z=0;z<ne;z++){auto q=eb.data()+96+z*24;memcpy(&es[z].p,q,4);memcpy(&es[z].c,q+4,4);memcpy(&es[z].cand,q+8,2);es[z].typ=q[10];memcpy(&es[z].perm,q+16,8);if(es[z].typ==0){par[es[z].c]=es[z].p;ca[es[z].c]=es[z].cand;}}
 vector<array<uint16_t,11>> rows(NS);vector<uint8_t>kk(NS);rows[0].fill(0);for(u32 c=1;c<NS;c++){u32 p=par[c];rows[c].fill(0);kk[c]=kk[p]+1;for(int i=0;i<kk[p];i++)rows[c][i]=rows[p][i];rows[c][kk[p]]=ca[c];sort(rows[c].begin(),rows[c].begin()+kk[c]);}
 vector<Key> ks(NS);for(u32 i=0;i<NS;i++)ks[i]=keyx(kk[i],rows[i].data());cerr<<"base built\n";
 vector<u32> targets;vector<int>support;ifstream rf("/tmp/target_rows_sicm0001.bin",ios::binary);while(1){u32 gi,ord;unsigned char k0,res;rf.read((char*)&gi,4);rf.read((char*)&ord,4);rf.read((char*)&k0,1);rf.read((char*)&res,1);if(!rf)break;uint16_t ms[11]={};rf.read((char*)ms,2*k0);unsigned un=0;for(int i=0;i<k0;i++)un|=ms[i];targets.push_back(gi);support.push_back(__builtin_popcount(un));}
 vector<char>ist(NS);for(u32 x:targets)ist[x]=1;
 vector<u32> minp(NS,0xffffffff);vector<uint8_t>mint(NS);for(auto&e:es)if(ist[e.c]){if(minp[e.c]==0xffffffff||ks[e.p]<ks[minp[e.c]]){minp[e.c]=e.p;mint[e.c]=e.typ;}}
 cerr<<"minp built\n";
 // sort target row indices independently by support and minimum-parent key
 vector<vector<u32>> bysup(14);
 for(u32 i=0;i<targets.size();i++)bysup[support[i]].push_back(i);
 for(int s=12;s<=13;s++)sort(bysup[s].begin(),bysup[s].end(),[&](u32 a,u32 b){return ks[minp[targets[a]]]<ks[minp[targets[b]]];});
 vector<u32>ord=bysup[12];ord.insert(ord.end(),bysup[13].begin(),bysup[13].end());
 auto keyOfRowIndex=[&](u32 rowidx){return ks[minp[targets[rowidx]]];};

 vector<pair<size_t,size_t>> segments={{0,bysup[12].size()},{bysup[12].size(),ord.size()}};
 filesystem::create_directories("/tmp/e19scanprod/manifest_xorshift16_closure6000");
 {
  ofstream ob("/tmp/e19scanprod/manifest_xorshift16_closure6000/ordinals_u32.bin",ios::binary);
  ob.write((char*)ord.data(),4*ord.size());
 }
 auto crc32=[&](const vector<u32>&v,size_t off,size_t n){
  uint32_t crc=0xffffffffU;
  static uint32_t tab[256];static bool init=false;
  if(!init){for(uint32_t i=0;i<256;i++){uint32_t c=i;for(int k=0;k<8;k++)c=(c&1)?0xedb88320U^(c>>1):(c>>1);tab[i]=c;}init=true;}
  for(size_t z=off;z<off+n;z++){uint32_t x=v[z];for(int b=0;b<4;b++){crc=tab[(crc^(x&255))&255]^(crc>>8);x>>=8;}}
  return crc^0xffffffffU;
 };
 auto packkey=[&](Key k)->unsigned long long{return ((unsigned long long)k.hi<<16)|k.lo;};
 const unsigned long long sentinel=220ULL<<16;
 struct Out{size_t start;int rows,keys,nodes,t2;unsigned long long lo,hi;int support;};
 vector<Out> outs;
 int budget=6000,maxrows=4096;vector<u32> stamp(NS,0);u32 tick=0;
 auto statnodes=[] (vector<int>&v){sort(v.begin(),v.end());double mean=0;for(int x:v)mean+=x;mean/=v.size();return string(" mean")+to_string(mean)+" p50 "+to_string(v[v.size()/2])+" p90 "+to_string(v[v.size()*9/10])+" p99 "+to_string(v[v.size()*99/100])+" max "+to_string(v.back());};
 for(auto seg:segments){
  tick++;int curn=0,curr=0,curt2=0,curkeys=0;size_t shardStart=seg.first;unsigned long long lo=0;
  size_t zpos=seg.first;
  while(zpos<seg.second){
   size_t zend=zpos+1;Key k0=keyOfRowIndex(ord[zpos]);
   while(zend<seg.second&&keyOfRowIndex(ord[zend])==k0)zend++;
   vector<u32> ns;int gt2=0;
   for(size_t q=zpos;q<zend;q++){u32 row=ord[q];u32 st=targets[row];ns.push_back(st);if(mint[st]==2)gt2++;u32 x=minp[st];while(true){ns.push_back(x);if(x==0)break;x=par[x];}}
   sort(ns.begin(),ns.end());ns.erase(unique(ns.begin(),ns.end()),ns.end());
   int marg=0;for(u32 x:ns)if(stamp[x]!=tick)marg++;int gr=zend-zpos;
   if(curn>0&&(curn+marg>budget||curr+gr>maxrows)){
    outs.push_back({shardStart,curr,curkeys,curn,curt2,lo,packkey(k0),(int)(seg.first==0?12:13)});
    shardStart=zpos;lo=packkey(k0);tick++;curn=0;curr=0;curt2=0;curkeys=0;marg=0;for(u32 x:ns)if(stamp[x]!=tick)marg++;
   }
   for(u32 x:ns)stamp[x]=tick;curn+=marg;curr+=gr;curt2+=gt2;curkeys++;zpos=zend;
  }
  if(curr)outs.push_back({shardStart,curr,curkeys,curn,curt2,lo,sentinel,(int)(seg.first==0?12:13)});
 }
 string keyspec="xorshift16-r4:mx(x,c)=((z+(z<<<3)+31159)%2^16)^^^((z+(z<<<3)+31159)%2^16>>>5) where z=((x+c)%2^16)^^^(((x+c)%2^16)>>>7);v0=deg+12*c3+144*c4+1728*c5;e0=card;4rounds;low=(card+13*s+sum mx(v4,30731)+sum(mx(e4,39043)+3*e4))%2^16;key=(s*16+card)*2^16+low";
 ofstream mj("/tmp/e19scanprod/manifest_xorshift16_closure6000/shards.jsonl");
 vector<int> nsout,rsout,t2out;
 for(size_t i=0;i<outs.size();i++){auto&o=outs[i];
  mj<<"{\"shard\":"<<i<<",\"kind\":\"coloring_keycomplete_minparent_xorshift16r4_closurecost6000\",\"support\":"<<o.support
    <<",\"lo\":"<<o.lo<<",\"hi\":"<<o.hi<<",\"key_spec\":\""<<keyspec<<"\",\"ordinal_offset\":"<<o.start
    <<",\"row_count\":"<<o.rows<<",\"key_count\":"<<o.keys<<",\"ordinals_crc32\":"<<crc32(ord,o.start,o.rows)
    <<",\"capacity\":4096,\"simulated_closure_nodes\":"<<o.nodes<<",\"simulated_type2\":"<<o.t2<<"}\n";
  nsout.push_back(o.nodes);rsout.push_back(o.rows);t2out.push_back(o.t2);
 }
 cerr<<"emitted xorshift16 manifest shards "<<outs.size()<<" nodes"<<statnodes(nsout)<<" rows"<<statnodes(rsout)<<" type2"<<statnodes(t2out)<<"\n";
 // assigned key collision stats
 map<Key,u32> cnt;for(u32 i=0;i<targets.size();i++)cnt[keyOfRowIndex(i)]++;vector<u32> vv;for(auto&p:cnt)vv.push_back(p.second);sort(vv.begin(),vv.end());double mean=0;for(auto x:vv)mean+=x;mean/=vv.size();cerr<<"assigned key distinct "<<vv.size()<<" meanbucket "<<mean<<" p50 "<<vv[vv.size()/2]<<" p90 "<<vv[vv.size()*9/10]<<" p99 "<<vv[vv.size()*99/100]<<" max "<<vv.back()<<"\n";
}
