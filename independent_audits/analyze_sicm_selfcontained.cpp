#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream sf("/tmp/sicm0001_edges.bin",ios::binary);vector<unsigned char>d((istreambuf_iterator<char>(sf)),{});
 size_t m=d.size()/24;uint64_t I=0;for(int i=0;i<13;i++)I|=(uint64_t)i<<(4*i);
 struct Rec{uint32_t pid,cid;uint16_t cand;uint8_t fl;uint64_t perm;};
 vector<Rec> es(m);
 size_t maxcid=0;uint64_t defs=0,refs=0;
 for(size_t z=0;z<m;z++){auto p=d.data()+24*z;auto &e=es[z];memcpy(&e.pid,p,4);memcpy(&e.cid,p+4,4);memcpy(&e.cand,p+8,2);e.fl=p[10];memcpy(&e.perm,p+16,8);maxcid=max<size_t>(maxcid,e.cid);if(e.fl==0)defs++;else if(e.fl==1)refs++;}
 size_t n=maxcid+1;
 cerr<<"edges "<<m<<" maxcid "<<maxcid<<" n "<<n<<" defs "<<defs<<" refs "<<refs<<"\n";
 struct St{uint8_t c=255,k=0,support=0,mb=0;vector<uint16_t> ms;};
 vector<St> st(n);st[0].c=0;
 uint64_t defseen=0,baddef=0,badparent=0;
 vector<uint8_t> defined(n,0);defined[0]=1;
 for(auto &e:es){
  if(e.fl!=0)continue;
  if(defined[e.cid]){baddef++;continue;}
  if(!defined[e.pid]){badparent++;continue;}
  auto ms=st[e.pid].ms;
  auto it=lower_bound(ms.begin(),ms.end(),e.cand);
  ms.insert(it,e.cand);
  auto &x=st[e.cid];x.ms=ms;x.k=ms.size();int pc=__builtin_popcount(e.cand);int cc=pc==3?2:pc==4?5:9;x.c=st[e.pid].c+cc;
  uint16_t cov=0;int mb=0;for(auto r:ms){cov|=r;mb=max(mb,(int)__builtin_popcount(r));}
  x.support=__builtin_popcount(cov);x.mb=mb;defined[e.cid]=1;defseen++;
 }
 cerr<<"defseen "<<defseen<<" baddef "<<baddef<<" badparent "<<badparent<<"\n";
 map<int,uint64_t> costhist;for(size_t i=0;i<n;i++)costhist[st[i].c]++;
 vector<int> iid(n,-1);int ni=0;for(size_t i=0;i<n;i++)if(st[i].c<22)iid[i]=ni++;
 vector<vector<uint32_t>> rev(ni);vector<uint8_t> good(ni,0);deque<uint32_t> q;
 auto costterm=[&](uint32_t i){return st[i].c>=22&&st[i].support>=12&&6<=st[i].k&&st[i].k<=11&&st[i].mb<=5;};
 uint64_t allInt=0,defInt=0,refInt=0,term=0,termgood=0;
 for(auto &e:es){
  bool intt=iid[e.cid]>=0;
  if(intt){allInt++;if(e.fl==0)defInt++;else if(e.fl==1)refInt++;rev[iid[e.cid]].push_back(e.pid);}
  else {term++;if(costterm(e.cid)){termgood++;if(iid[e.pid]>=0&&!good[iid[e.pid]]){good[iid[e.pid]]=1;q.push_back(iid[e.pid]);}}}
 }
 while(!q.empty()){auto t=q.front();q.pop_front();for(auto src:rev[t])if(iid[src]>=0&&!good[iid[src]]){good[iid[src]]=1;q.push_back(iid[src]);}}
 uint64_t ng=0;for(auto x:good)ng+=x;
 uint64_t gdef=0,gref=0,idn=0,nonid=0,badorder=0;
 uint64_t parentRowsSum=0,targetRowsSum=0,bothRowsSum=0;map<int,uint64_t> parentK,targetK;
 uint64_t defParentRows=0,defTargetRows=0,defCountRows=0;
 for(auto&e:es){
  if(e.pid>=e.cid)badorder++;
  if(iid[e.pid]<0||iid[e.cid]<0||!good[iid[e.pid]]||!good[iid[e.cid]])continue;
  if(e.fl==0){gdef++;defParentRows+=st[e.pid].k;defTargetRows+=st[e.cid].k;defCountRows++;continue;}if(e.fl!=1)continue;
  gref++;if(e.perm==I)idn++;else nonid++;
  parentRowsSum+=st[e.pid].k;targetRowsSum+=st[e.cid].k;bothRowsSum+=st[e.pid].k+st[e.cid].k;parentK[st[e.pid].k]++;targetK[st[e.cid].k]++;
 }
 cout<<"internal states "<<ni<<" edges "<<allInt<<" def/ref "<<defInt<<"/"<<refInt<<" terminal "<<term<<" goodterm "<<termgood<<"\n";
 cout<<"good states "<<ng<<" def/ref "<<gdef<<"/"<<gref<<" identity/nonid "<<idn<<"/"<<nonid<<" badorder "<<badorder<<"\n";

 // artifact outputs: internal-id good flags and compact filtered reference records
 vector<uint8_t> outflags;outflags.reserve(ni);
 for(int ii=0;ii<ni;ii++)outflags.push_back(good[ii]);
 {FILE*fo=fopen("/tmp/internal_completable_flags_selfcontained.bin","wb");fwrite(outflags.data(),1,outflags.size(),fo);fclose(fo);} 
 {FILE*fo=fopen("/tmp/internal_edges_good_selfcontained_ie01.bin","wb");fwrite("IE01",1,4,fo);} 

 cout<<"defrows parent "<<defParentRows<<" target "<<defTargetRows<<" mean both "<<(double)(defParentRows+defTargetRows)/max<uint64_t>(1,defCountRows)<<"\n";
 cout<<"rows parent "<<parentRowsSum<<" target "<<targetRowsSum<<" both "<<bothRowsSum<<" mean parent "<<(double)parentRowsSum/max<uint64_t>(1,gref)<<" both "<<(double)bothRowsSum/max<uint64_t>(1,gref)<<"\n";
 cout<<"costhist";for(auto [k,v]:costhist)cout<<" "<<k<<":"<<v;cout<<"\n";
 cout<<"parentK";for(auto [k,v]:parentK)cout<<" "<<k<<":"<<v;cout<<"\n";
 cout<<"targetK";for(auto [k,v]:targetK)cout<<" "<<k<<":"<<v;cout<<"\n";
}
