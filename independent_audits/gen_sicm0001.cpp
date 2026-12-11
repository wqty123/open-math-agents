#include <bits/stdc++.h>
using namespace std;
#define set nauty_set
#include "nauty.h"
struct Rec{uint8_t k; uint16_t m[11];};
struct Key{uint64_t w[24];uint8_t k;bool operator==(Key const&o)const{return k==o.k&&!memcmp(w,o.w,sizeof(w));}};
struct KeyHash{size_t operator()(Key const&x)const{uint64_t h=x.k+0x9e3779b97f4a7c15ULL;for(int i=0;i<24;i++){uint64_t z=x.w[i]+0x9e3779b97f4a7c15ULL+h;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;h^=z^(z>>31);h=h*0x9e3779b97f4a7c15ULL+(h>>7);}return (size_t)h;}};
struct Edge{uint32_t parent,child;uint16_t tm;uint8_t type;uint64_t perm;};
static inline void build_graph(const uint16_t*ms,int k,graph*g,int m){
 int n=13+k;EMPTYGRAPH(g,m,n);
 for(int b=0;b<k;b++)for(int x=0;x<13;x++)if((ms[b]>>x)&1)ADDONEEDGE(g,x,13+b,m);
}
static inline Key graph_key(const graph*g,int k){Key key{};memcpy(key.w,g,(13+k)*sizeof(graph));key.k=k;return key;}
static inline Key canon_key(const uint16_t*ms,int k,uint64_t*perm52out=nullptr,int*labout=nullptr){
 int n=13+k,m=1;graph g[24],cg[24];int lab[24],ptn[24],orbits[24];
 DEFAULTOPTIONS_GRAPH(options);statsblk stats;options.getcanon=TRUE;options.defaultptn=FALSE;
 build_graph(ms,k,g,m);
 for(int i=0;i<n;i++){lab[i]=i;ptn[i]=1;}ptn[12]=ptn[n-1]=0;
 memset(cg,0,sizeof(cg));densenauty(g,lab,ptn,orbits,&options,&stats,m,n,cg);
 if(labout)memcpy(labout,lab,n*sizeof(int));
 return graph_key(cg,k);
}
int main(int argc,char**argv){
 ifstream in("/tmp/unified_states_all.bin",ios::binary);vector<char> buf((istreambuf_iterator<char>(in)),{});
 vector<Rec> rs;size_t pos=0;while(pos<buf.size()){Rec r{};r.k=(uint8_t)buf[pos++];for(int i=0;i<r.k;i++){r.m[i]=(uint8_t)buf[pos]|((uint16_t)(uint8_t)buf[pos+1]<<8);pos+=2;}rs.push_back(r);}
 cerr<<"loaded "<<rs.size()<<"\n";
 // catalog keys: input rows are already canonical, so constructing the incidence graph is enough
 unordered_map<Key,uint32_t,KeyHash> idxof;idxof.reserve(rs.size()*1.3);
 vector<char> hasrep(rs.size(),0);vector<array<uint16_t,11>> rep(rs.size());vector<array<int,24>> clab(rs.size());
 for(uint32_t i=0;i<rs.size();i++){
  graph g[24];memset(g,0,sizeof(g));build_graph(rs[i].m,rs[i].k,g,1);Key key=graph_key(g,rs[i].k);
  if(idxof.count(key)){cerr<<"duplicate catalog key at "<<i<<"\n";return 1;}idxof[key]=i;
 }
 cerr<<"keys built\n";
 // lexicographic combinations by size
 vector<uint16_t> cand[6];
 for(int sz=3;sz<=5;sz++){
  vector<int> cur(sz);
  function<void(int,int)> rec=[&](int z,int st){if(z==sz){int m=0;for(int x:cur)m|=1<<x;cand[sz].push_back(m);return;}for(int x=st;x<13;x++){cur[z]=x;rec(z+1,x+1);}};
  rec(0,0);
 }
 int cost[6]={0};cost[3]=2;cost[4]=5;cost[5]=9;
 // root defined
 hasrep[0]=1;rep[0].fill(0);
 // canonical lab of root is not needed for incoming references, but initialize identity
 for(int i=0;i<24;i++)clab[0][i]=i;
 vector<array<int,13>> permstore;permstore.reserve(8000000);
 vector<Edge> edges;edges.reserve(16000000);
 vector<uint32_t> order(1,0),disc(rs.size(),UINT32_MAX);disc[0]=0;
 // layer offsets in catalog order
 vector<uint32_t> start(13,rs.size());uint32_t q=0;for(int k=0;k<=11;k++){start[k]=q;while(q<rs.size()&&rs[q].k==k)q++;}start[12]=q;
 unsigned long long scanstates=0,candtotal=0,legalct=0;
 int maxlev=argc>1?atoi(argv[1]):10;
 for(int lev=0;lev<=maxlev;lev++){
  auto t0=chrono::steady_clock::now();size_t edges0=edges.size();int missing=0;
  vector<uint32_t> cur;
  for(uint32_t x:order)if(rs[x].k==lev)cur.push_back(x);
  uint32_t expectcur=start[lev+1]-start[lev];
  if(cur.size()!=expectcur){cerr<<"discovery count mismatch level "<<lev<<" got "<<cur.size()<<" expect "<<expectcur<<"\n";return 1;}
  // Precompute parent data once, then scan candidate-major for kernel-friendly batching.
  uint32_t P=cur.size();
  vector<array<uint16_t,11>> pms(P);
  vector<array<uint8_t,13>> pds(P);vector<array<uint16_t,13>> pcgs(P);
  vector<array<uint8_t,11>> pss(P);
  vector<uint8_t> msv(P),costv(P);
  for(uint32_t qpi=0;qpi<P;qpi++){
   uint32_t pi=cur[qpi];
   if(!hasrep[pi]){missing++;continue;}
   array<uint16_t,11> pm=rep[pi];pms[qpi]=pm;
   int Ccost=0,pd[13]={};
   for(int i=0;i<lev;i++){int mm=pm[i];Ccost+=cost[__builtin_popcount((unsigned)mm)];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;pd[x]++;}}
   costv[qpi]=Ccost;
   for(int x=0;x<13;x++)pds[qpi][x]=pd[x];
   int MSZ=0;for(int i=0;i<lev;i++){int szl=__builtin_popcount((unsigned)pm[i]);MSZ=max(MSZ,szl);int ic=0;for(int j=0;j<lev;j++)if(i!=j&&(pm[i]&pm[j]))ic++;pss[qpi][i]=ic;}
   msv[qpi]=MSZ;
   array<uint16_t,13> pcg{};
   for(int i=0;i<lev;i++){
    int mm=pm[i],sum=0,vv[5],nv=0;
    while(mm){int x=__builtin_ctz(mm);mm&=mm-1;vv[nv++]=x;sum+=pd[x];}
    for(int z=0;z<nv;z++)pcg[vv[z]]+=sum-pd[vv[z]];
   }
   pcgs[qpi]=pcg;
   if(Ccost+2<=23)scanstates++;
  }
  for(int sz=3;sz<=5;sz++){
   vector<uint32_t> elig;
   for(uint32_t qpi=0;qpi<P;qpi++)if(costv[qpi]+cost[sz]<=23)elig.push_back(qpi);
   for(uint16_t tm:cand[sz]){
    for(uint32_t qpi:elig){
     uint32_t pi=cur[qpi];
     candtotal++;
     auto &pm=pms[qpi];auto &pdsv=pds[qpi];auto &psv=pss[qpi];int MS=msv[qpi];
     bool bad=false;for(int i=0;i<lev;i++)if(__builtin_popcount((unsigned)(tm&pm[i]))>1){bad=true;break;}
     if(bad)continue;legalct++;
     int nd[13];for(int x=0;x<13;x++)nd[x]=pdsv[x];int mm=tm;while(mm){int x=__builtin_ctz(mm);mm&=mm-1;nd[x]++;}
     int ns=0;mm=tm;while(mm){int x=__builtin_ctz(mm);mm&=mm-1;ns+=nd[x];}
     // size-first/intersection-count exact child-max filter.
     // pss stores parent intersection counts; msv stores maximum parent line size.
     int maxsz=msv[qpi];
     if(sz<maxsz)continue;
     if(sz==maxsz){
      int candic=0,maxic=0;
      for(int i=0;i<lev;i++){
       bool inter=(tm&pm[i])!=0;
       if(inter)candic++;
       if(__builtin_popcount((unsigned)pm[i])==sz)maxic=max(maxic,(int)psv[i]+(inter?1:0));
      }
      if(candic<maxic)continue;
     }
     // construct child representative in sorted numeric line order
     array<uint16_t,11> cm{};int nk=lev+1;for(int i=0;i<lev;i++)cm[i]=pm[i];cm[lev]=tm;sort(cm.begin(),cm.begin()+nk);
     int lab[24]={};Key key=canon_key(cm.data(),nk,nullptr,lab);
     auto it=idxof.find(key);if(it==idxof.end()){cerr<<"child key missing level"<<lev+1<<" parent"<<pi<<"\n";return 1;}
     uint32_t ci=it->second;
     if(!hasrep[ci]){
      hasrep[ci]=1;rep[ci]=cm;for(int i=0;i<24;i++)clab[ci][i]=lab[i];
      disc[ci]=order.size();order.push_back(ci);
      edges.push_back({disc[pi],disc[ci],tm,0,0});
     }else{
      // source child canonical lab is lab; target canonical lab is clab[ci]
      int mp[24]={};for(int i=0;i<13+nk;i++)mp[lab[i]]=clab[ci][i];
      uint64_t perm=0;bool badperm=false;
      for(int x=0;x<13;x++){int y=mp[x];if(y<0||y>=13){badperm=true;break;}perm|=(uint64_t)y<<(4*x);}
      if(badperm){cerr<<"bad vertex perm parent"<<pi<<" child"<<ci<<"\n";return 1;}
      // validate the labeled line-set equality immediately
      uint16_t mapped[11];for(int i=0;i<nk;i++){int om=0,mm=cm[i];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;om|=1<<mp[x];}mapped[i]=om;}
      sort(mapped,mapped+nk);uint16_t want[11];for(int i=0;i<nk;i++)want[i]=rep[ci][i];sort(want,want+nk);
      if(memcmp(mapped,want,nk*sizeof(uint16_t))){cerr<<"iso mismatch parent"<<pi<<" child"<<ci<<"\n";return 1;}
      edges.push_back({disc[pi],disc[ci],tm,1,perm});
     }
    }
   }
  }
  auto t1=chrono::steady_clock::now();double dt=chrono::duration<double>(t1-t0).count();
  cerr<<"level "<<lev<<" scanned edges+"<<(edges.size()-edges0)<<" total "<<edges.size()<<" missing "<<missing<<" time "<<dt<<"\n";
  if(missing){cerr<<"missing representatives fatal\n";return 1;}
 }
 unsigned long long D=0,R=0,IR=0;for(auto&e:edges){if(e.type==0)D++;else{R++;if(e.perm==0x3210dcba987654ULL){} uint64_t id=0;for(int x=0;x<13;x++)id|=(uint64_t)x<<(4*x);if(e.perm==id)IR++;}}
 if(order.size()!=rs.size()){cerr<<"discovered order size mismatch "<<order.size()<<" vs "<<rs.size()<<"\n";return 1;}
 ofstream ordout("/tmp/sicm0001_order.bin",ios::binary);for(uint32_t x:order)ordout.write((char*)&x,4);
 ofstream out("/tmp/sicm0001_edges.bin",ios::binary);
 for(auto&e:edges)out.write((char*)&e,sizeof(e));
 cerr<<"DONE states "<<rs.size()<<" edges "<<edges.size()<<" D "<<D<<" R "<<R<<" identityR "<<IR<<" scanstates "<<scanstates<<" candidates "<<candtotal<<" legal "<<legalct<<"\n";
 cout<<"DONE states "<<rs.size()<<" edges "<<edges.size()<<" D "<<D<<" R "<<R<<" identityR "<<IR<<" scanstates "<<scanstates<<" candidates "<<candtotal<<" legal "<<legalct<<"\n";
}
