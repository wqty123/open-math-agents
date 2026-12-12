#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream in("/tmp/sicm0001.bin",ios::binary);vector<char> b((istreambuf_iterator<char>(in)),{});
 uint32_t tno=0;
 if(b.size()<64||memcmp(b.data(),"SICM0001",8)){cerr<<"bad magic\n";return 1;}
 uint32_t ns,ne;memcpy(&ns,b.data()+8,4);memcpy(&ne,b.data()+12,4);array<uint32_t,12> lc;memcpy(lc.data(),b.data()+16,48);
 vector<array<uint16_t,11>> rep(ns);vector<uint8_t> lvl(ns,255),def(ns,0),outc(ns,0),scost(ns,0),supp(ns,0);vector<uint32_t> bcode(ns,0);struct E{uint32_t parent,child;uint16_t cand;uint8_t typ;uint64_t perm;};vector<E> sedges;rep[0].fill(0);lvl[0]=0;def[0]=1;
 vector<uint16_t> cand[6];
 for(int sz=3;sz<=5;sz++){vector<int> cur(sz);function<void(int,int)> rec=[&](int z,int st){if(z==sz){int m=0;for(int x:cur)m|=1<<x;cand[sz].push_back(m);return;}for(int x=st;x<13;x++){cur[z]=x;rec(z+1,x+1);}};rec(0,0);}
 int cost[6]={0};cost[3]=2;cost[4]=5;cost[5]=9;auto calcstate=[&](uint32_t st){int c=0,um=0,bc=0;for(int i=0;i<lvl[st];i++){int mm=rep[st][i];c+=cost[__builtin_popcount((unsigned)mm)];um|=mm;while(mm){int x=__builtin_ctz(mm);mm&=mm-1;bc+=1<<x;}}scost[st]=c;supp[st]=__builtin_popcount((unsigned)um);bcode[st]=bc;};calcstate(0);size_t pos=64;uint32_t nextdef=1;unsigned long long edges=0,cnt[3]={},scanstates=0,candidates=0,legalct=0;
 uint64_t idperm=0;for(int x=0;x<13;x++)idperm|=(uint64_t)x<<(4*x);
 for(int lev=0;lev<=10;lev++){
  vector<uint32_t> curstates;
  for(uint32_t pi=0;pi<nextdef;pi++)if(lvl[pi]==lev)curstates.push_back(pi);
  uint32_t P=curstates.size();
  vector<array<uint16_t,11>> pms(P);vector<array<uint8_t,13>> pds(P);vector<array<uint16_t,13>> pcgs(P);vector<array<uint8_t,11>> pss(P);vector<uint8_t> msv(P),costv(P);
  for(uint32_t qpi=0;qpi<P;qpi++){
   uint32_t pi=curstates[qpi];auto pm=rep[pi];pms[qpi]=pm;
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
   for(uint16_t tm:cand[sz])for(uint32_t qpi=0;qpi<P;qpi++){
    if(costv[qpi]+cost[sz]>23)continue;
    candidates++;
    auto pm=pms[qpi];auto &pdsv=pds[qpi];auto &psv=pss[qpi];int MS=msv[qpi];
    int maxsz=msv[qpi];
    if(sz<maxsz){candidates--;continue;}
    bool bad=false;for(int i=0;i<lev;i++)if(__builtin_popcount((unsigned)(tm&pm[i]))>1){bad=true;break;}
    if(bad)continue;legalct++;
    if(sz==maxsz){
     int candic=0,maxic=0;
     for(int i=0;i<lev;i++){
      bool inter=(tm&pm[i])!=0;
      if(inter)candic++;
      if(__builtin_popcount((unsigned)pm[i])==sz)maxic=max(maxic,(int)psv[i]+(inter?1:0));
     }
     if(candic<maxic)continue;
    }
    if(pos>=b.size()){cerr<<"stream underrun edge "<<edges<<" lev "<<lev<<"\n";return 1;}
    uint8_t typ=b[pos++];edges++;if(outc[curstates[qpi]]<255)outc[curstates[qpi]]++;if(typ>2){cerr<<"bad type\n";return 1;}cnt[typ]++;
    uint16_t cm[11]={};for(int i=0;i<lev;i++)cm[i]=pm[i];cm[lev]=tm;sort(cm,cm+lev+1);
    if(typ==0){
     uint32_t child=nextdef++;if(curstates[qpi]==3662)sedges.push_back({curstates[qpi],child,tm,typ,0});
     if(child>=ns){cerr<<"too many definitions\n";return 1;}
     if(def[child]){cerr<<"duplicate definition\n";return 1;}
     def[child]=1;lvl[child]=lev+1;copy(cm,cm+lev+1,rep[child].begin());calcstate(child);
    }else{
     if(pos+3>b.size()){cerr<<"ref underrun\n";return 1;}
     uint32_t child=(unsigned char)b[pos]|((uint32_t)(unsigned char)b[pos+1]<<8)|((uint32_t)(unsigned char)b[pos+2]<<16);pos+=3;
     if(child>=nextdef||!def[child]){cerr<<"forward/undefined reference edge "<<edges-1<<" child "<<child<<" nextdef "<<nextdef<<"\n";return 1;}
     if(lvl[child]!=lev+1){cerr<<"bad reference level\n";return 1;}
     uint64_t perm=idperm;if(typ==2){if(pos+7>b.size()){cerr<<"perm underrun\n";return 1;}perm=0;for(int z=0;z<7;z++)perm|=(uint64_t)(unsigned char)b[pos+z]<<(8*z);pos+=7;}
     if(curstates[qpi]==3662)sedges.push_back({curstates[qpi],child,tm,typ,perm});
     int mp[13];for(int x=0;x<13;x++)mp[x]=(perm>>(4*x))&15;
     vector<int> inv(13,-1);bool ok=true;for(int x=0;x<13;x++){if(mp[x]<0||mp[x]>=13||inv[mp[x]]>=0)ok=false;else inv[mp[x]]=x;}
     if(!ok){cerr<<"invalid permutation\n";return 1;}
     uint16_t mapped[11];for(int i=0;i<lev+1;i++){int om=0,mm2=cm[i];while(mm2){int x=__builtin_ctz(mm2);mm2&=mm2-1;om|=1<<mp[x];}mapped[i]=om;}
     sort(mapped,mapped+lev+1);uint16_t want[11];copy(rep[child].begin(),rep[child].begin()+lev+1,want);sort(want,want+lev+1);
     if(memcmp(mapped,want,(lev+1)*sizeof(uint16_t))){cerr<<"reference mismatch edge "<<edges-1<<" child "<<child<<"\n";return 1;}
    }
   }
  }
 }
 if(edges!=ne){cerr<<"edge count mismatch got "<<edges<<" header "<<ne<<"\n";return 1;}
 if(nextdef!=ns){cerr<<"nextdef mismatch "<<nextdef<<" ns "<<ns<<"\n";return 1;}
 if(pos!=b.size()){cerr<<"trailing bytes pos "<<pos<<" size "<<b.size()<<"\n";return 1;}
 array<uint32_t,12> got{};for(uint8_t x:lvl)if(x<12)got[x]++;
 if(got!=lc){cerr<<"levelcounts mismatch\n";return 1;}


 auto printstate=[&](uint32_t st){cerr<<"state "<<st<<" lev"<<(int)lvl[st]<<" cost"<<(int)scost[st]<<" supp"<<(int)supp[st]<<" code"<<bcode[st]<<" rows";for(int i=0;i<lvl[st];i++)cerr<<" "<<rep[st][i];cerr<<"\n";};
 printstate(3662);
 cerr<<"selected edges\n";
 for(auto e:sedges){cerr<<"edge parent"<<e.parent<<" cand"<<e.cand<<" typ"<<(int)e.typ<<" child"<<e.child<<" perm"<<hex<<e.perm<<dec<<"\n";printstate(e.child);}
 int MAXB=100000;vector<uint32_t> freq(MAXB),outsum(MAXB),mxout(MAXB);
 for(uint32_t i=0;i<ns;i++)if(bcode[i]<MAXB){freq[bcode[i]]++;outsum[bcode[i]]+=outc[i];mxout[bcode[i]]=max<uint32_t>(mxout[bcode[i]],outc[i]);}
 vector<tuple<uint32_t,uint32_t,uint32_t,int>> vv;
 for(int c=0;c<MAXB;c++)if(freq[c])vv.push_back({freq[c],outsum[c],mxout[c],c});
 sort(vv.begin(),vv.end());
 cerr<<"smallest nonzero buckets freq,outsum,maxout,code:\n";
 for(int z=0;z<40&&z<(int)vv.size();z++)cerr<<get<0>(vv[z])<<","<<get<1>(vv[z])<<","<<get<2>(vv[z])<<","<<get<3>(vv[z])<<"\n";
 cerr<<"smallest buckets with positive outgoing:\n";
 int shown=0;for(auto t:vv)if(get<1>(t)>0){cerr<<get<0>(t)<<","<<get<1>(t)<<","<<get<2>(t)<<","<<get<3>(t)<<"\n";if(++shown>=40)break;}
 shown=0;
 for(auto t:vv){
  if(get<1>(t)==0)continue;int code=get<3>(t);cerr<<"detail code "<<code<<" states:";
  for(uint32_t i=0;i<ns;i++)if((int)bcode[i]==code)cerr<<" [st"<<i<<" lev"<<(int)lvl[i]<<" cost"<<(int)scost[i]<<" supp"<<(int)supp[i]<<" out"<<(int)outc[i]<<" rows";
  cerr<<"\n";if(++shown>=8)break;
 }
 cerr<<"target rows "<<tno<<"\n";
 cerr<<"VALID states "<<ns<<" edges "<<edges<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" scanstates "<<scanstates<<" candidates "<<candidates<<" legal "<<legalct<<"\n";
 cout<<"VALID states "<<ns<<" edges "<<edges<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" scanstates "<<scanstates<<" candidates "<<candidates<<" legal "<<legalct<<"\n";
}
