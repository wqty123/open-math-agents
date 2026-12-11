#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream in("/tmp/dvfec_qscm0006.bin",ios::binary);vector<char> b((istreambuf_iterator<char>(in)),{});
 if(b.size()<64||memcmp(b.data(),"DVCM0006",8)){cerr<<"bad magic\n";return 1;}
 uint32_t ns,ne;memcpy(&ns,b.data()+8,4);memcpy(&ne,b.data()+12,4);array<uint32_t,12> lc;memcpy(lc.data(),b.data()+16,48);
 vector<array<uint16_t,11>> rep(ns);vector<uint8_t> lvl(ns,255),def(ns,0);rep[0].fill(0);lvl[0]=0;def[0]=1;
 vector<uint16_t> cand[6];
 for(int sz=3;sz<=5;sz++){vector<int> cur(sz);function<void(int,int)> rec=[&](int z,int st){if(z==sz){int m=0;for(int x:cur)m|=1<<x;cand[sz].push_back(m);return;}for(int x=st;x<13;x++){cur[z]=x;rec(z+1,x+1);}};rec(0,0);}
 int cost[6]={0};cost[3]=2;cost[4]=5;cost[5]=9;size_t pos=64;uint32_t nextdef=1;unsigned long long edges=0,cnt[3]={},scanstates=0,candidates=0,legalct=0,thist[12]={};
 vector<uint8_t> mbacc(4096,0);vector<uint32_t>mbstate(4096,0);uint32_t mbactive=0;
 uint64_t idperm=0;for(int x=0;x<13;x++)idperm|=(uint64_t)x<<(4*x);
 ofstream rbo("/tmp/rmb001_qscm_type2_first4096.bin",ios::binary);rbo.write("RMB001  ",8);uint32_t rh[6]={4096,4096,0,13,11,80};rbo.write((char*)rh,24);vector<uint8_t> rz(32,0);rbo.write((char*)rz.data(),32);uint32_t rwritten=0;
 for(int lev=0;lev<=10;lev++){
  vector<uint32_t> curstates;
  for(uint32_t pi=0;pi<nextdef;pi++)if(lvl[pi]==lev)curstates.push_back(pi);
  uint32_t P=curstates.size();mbactive=0;
  vector<array<uint16_t,11>> pms(P);vector<array<uint8_t,13>> pds(P);vector<array<uint16_t,13>> pcgs(P);vector<array<uint8_t,11>> pss(P);vector<uint8_t> msv(P),costv(P);
  for(uint32_t qpi=0;qpi<P;qpi++){
   uint32_t pi=curstates[qpi];auto pm=rep[pi];pms[qpi]=pm;
   int Ccost=0,pd[13]={};
   for(int i=0;i<lev;i++){int mm=pm[i];Ccost+=cost[__builtin_popcount((unsigned)mm)];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;pd[x]++;}}
   costv[qpi]=Ccost;
   for(int x=0;x<13;x++)pds[qpi][x]=pd[x];
   int ps[11],MS=0;for(int i=0;i<lev;i++){int z=0,mm=pm[i];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;z+=pd[x];}ps[i]=z+5*__builtin_popcount((unsigned)pm[i]);MS=max(MS,ps[i]);pss[qpi][i]=ps[i];}
   msv[qpi]=MS;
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
    bool mbtrack=(lev==10&&sz==3&&tm==145&&mbactive<4096);
    uint32_t mbpos=mbactive;
    if(lev==10&&sz==3&&tm==145){if(mbactive<4096)mbstate[mbactive]=curstates[qpi];mbactive++;}
    candidates++;
    auto pm=pms[qpi];auto &pdsv=pds[qpi];auto &psv=pss[qpi];int MS=msv[qpi];
    bool bad=false;for(int i=0;i<lev;i++)if(__builtin_popcount((unsigned)(tm&pm[i]))>1){bad=true;break;}
    if(bad)continue;legalct++;
    int nd[13];for(int x=0;x<13;x++)nd[x]=pdsv[x];int mm=tm;while(mm){int x=__builtin_ctz(mm);mm&=mm-1;nd[x]++;}
    int nsig=0;mm=tm;while(mm){int x=__builtin_ctz(mm);mm&=mm-1;nsig+=nd[x];}
    bool hit=false;for(int i=0;i<lev;i++)if((tm&pm[i])&&psv[i]==MS){hit=true;break;}
    int wsnew=nsig+5*sz;
    int maxprim=MS+(hit?1:0);
    if(lev && wsnew<maxprim)continue;
    if(lev && wsnew==maxprim){
     int endpoints[5],ne2=0,D=0;mm=tm;
     while(mm){int x=__builtin_ctz(mm);mm&=mm-1;endpoints[ne2++]=x;D+=pdsv[x];}
     int inter[11],aa[13]={};
     for(int i=0;i<lev;i++){
      inter[i]=(tm&pm[i])?1:0;
      if(inter[i]){int mm2=pm[i];while(mm2){int x=__builtin_ctz(mm2);mm2&=mm2-1;aa[x]++;}}
     }
     int newsec=0;
     for(int z=0;z<ne2;z++){int x=endpoints[z];int cc=pcgs[qpi][x]+D-pdsv[x]+sz-1;newsec+=cc*cc;}
     int maxsec=0;
     for(int i=0;i<lev;i++)if(psv[i]+inter[i]==maxprim){
      int ss=0,mm2=pm[i];
      while(mm2){
       int x=__builtin_ctz(mm2);mm2&=mm2-1;
       int delta=((tm>>x)&1)?(D-pdsv[x]+sz-1):aa[x];
       int cc=pcgs[qpi][x]+delta;ss+=cc*cc;
      }
      maxsec=max(maxsec,ss);
     }
     if(newsec<maxsec)continue;
    }
    if(mbtrack)mbacc[mbpos]=1;
    if(pos>=b.size()){cerr<<"stream underrun edge "<<edges<<" lev "<<lev<<"\n";return 1;}
    uint8_t typ=b[pos++];edges++;if(typ>2){cerr<<"bad type\n";return 1;}cnt[typ]++;
    uint16_t cm[11]={};for(int i=0;i<lev;i++)cm[i]=pm[i];cm[lev]=tm;sort(cm,cm+lev+1);
    if(typ==0){
     uint32_t child=nextdef++;
     if(child>=ns){cerr<<"too many definitions\n";return 1;}
     if(def[child]){cerr<<"duplicate definition\n";return 1;}
     def[child]=1;lvl[child]=lev+1;copy(cm,cm+lev+1,rep[child].begin());
    }else{
     if(pos+3>b.size()){cerr<<"ref underrun\n";return 1;}
     uint32_t child=(unsigned char)b[pos]|((uint32_t)(unsigned char)b[pos+1]<<8)|((uint32_t)(unsigned char)b[pos+2]<<16);pos+=3;
     if(child>=nextdef||!def[child]){cerr<<"forward/undefined reference edge "<<edges-1<<" child "<<child<<" nextdef "<<nextdef<<"\n";return 1;}
     if(lvl[child]!=lev+1){cerr<<"bad reference level\n";return 1;}
     uint64_t perm=idperm;if(typ==2){if(pos+7>b.size()){cerr<<"perm underrun\n";return 1;}perm=0;for(int z=0;z<7;z++)perm|=(uint64_t)(unsigned char)b[pos+z]<<(8*z);pos+=7;}
     int mp[13];for(int x=0;x<13;x++)mp[x]=(perm>>(4*x))&15;
     vector<int> inv(13,-1);bool ok=true;for(int x=0;x<13;x++){if(mp[x]<0||mp[x]>=13||inv[mp[x]]>=0)ok=false;else inv[mp[x]]=x;}
     if(!ok){cerr<<"invalid permutation\n";return 1;}
     uint16_t mapped[11];for(int i=0;i<lev+1;i++){int om=0,mm2=cm[i];while(mm2){int x=__builtin_ctz(mm2);mm2&=mm2-1;om|=1<<mp[x];}mapped[i]=om;}
     sort(mapped,mapped+lev+1);uint16_t want[11];copy(rep[child].begin(),rep[child].begin()+lev+1,want);sort(want,want+lev+1);
     if(memcmp(mapped,want,(lev+1)*sizeof(uint16_t))){cerr<<"reference mismatch edge "<<edges-1<<" child "<<child<<"\n";return 1;}
     if(typ==2)thist[lev]++;if(typ==2&&lev==10&&rwritten<4096){
      vector<uint8_t> rec(80,0);
      auto put32=[&](int off,uint32_t v){memcpy(rec.data()+off,&v,4);};
      auto put16=[&](int off,uint16_t v){memcpy(rec.data()+off,&v,2);};
      put32(0,curstates[qpi]);put32(4,child);rec[8]=lev;rec[9]=lev+1;put16(10,tm);
      memcpy(rec.data()+16,&perm,8);
      for(int z=0;z<11;z++)put16(24+2*z,z<=lev?cm[z]:0);
      for(int z=0;z<11;z++)put16(48+2*z,z<=lev?rep[child][z]:0);
      rbo.write((char*)rec.data(),80);rwritten++;
     }
    }
   }
  }
 }
 if(edges!=ne){cerr<<"edge count mismatch got "<<edges<<" header "<<ne<<"\n";return 1;}
 if(nextdef!=ns){cerr<<"nextdef mismatch "<<nextdef<<" ns "<<ns<<"\n";return 1;}
 if(pos!=b.size()){cerr<<"trailing bytes pos "<<pos<<" size "<<b.size()<<"\n";return 1;}
 array<uint32_t,12> got{};for(uint8_t x:lvl)if(x<12)got[x]++;
 if(got!=lc){cerr<<"levelcounts mismatch\n";return 1;}
 cerr<<"mbactive "<<mbactive<<" mbaccepts ";for(int z=0;z<4096;z++)if(mbacc[z])cerr<<z<<","<<mbstate[z]<<";";cerr<<"\n";
 rbo.seekp(12);rbo.write((char*)&rwritten,4);rbo.seekp(0,ios::end);
 for(int l=0;l<=10;l++)cerr<<"type2lev "<<l<<" "<<thist[l]<<"\n";cerr<<"refbatch written "<<rwritten<<"\n";
 cerr<<"VALID states "<<ns<<" edges "<<edges<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" scanstates "<<scanstates<<" candidates "<<candidates<<" legal "<<legalct<<"\n";
 cout<<"VALID states "<<ns<<" edges "<<edges<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" scanstates "<<scanstates<<" candidates "<<candidates<<" legal "<<legalct<<"\n";
}
