#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream in("/tmp/dvfec_qs0006.bin",ios::binary);vector<char> b((istreambuf_iterator<char>(in)),{});
 ofstream trout("/tmp/target_rows_qs0006.bin",ios::binary);uint32_t tno=0;
 if(b.size()<64||memcmp(b.data(),"DVFC0006",8)){cerr<<"bad magic\n";return 1;}
 uint32_t ns,ne;memcpy(&ns,b.data()+8,4);memcpy(&ne,b.data()+12,4);array<uint32_t,12> lc;memcpy(lc.data(),b.data()+16,48);
 vector<array<uint16_t,11>> rep(ns);vector<uint8_t> lvl(ns,255),def(ns,0);rep[0].fill(0);lvl[0]=0;def[0]=1;
 vector<uint16_t> cand[6];
 for(int sz=3;sz<=5;sz++){vector<int> cur(sz);function<void(int,int)> rec=[&](int z,int st){if(z==sz){int m=0;for(int x:cur)m|=1<<x;cand[sz].push_back(m);return;}for(int x=st;x<13;x++){cur[z]=x;rec(z+1,x+1);}};rec(0,0);}
 int cost[6]={0};cost[3]=2;cost[4]=5;cost[5]=9;size_t pos=64;uint32_t nextdef=1;unsigned long long edges=0,cnt[3]={},scanstates=0,candidates=0,legalct=0;
 uint64_t idperm=0;for(int x=0;x<13;x++)idperm|=(uint64_t)x<<(4*x);
 for(uint32_t pi=0;pi<ns;pi++){
  if(!def[pi]){cerr<<"undefined state at stream position "<<pi<<"\n";return 1;}
  int lev=lvl[pi];auto pm=rep[pi];int Ccost=0,pd[13]={};
  for(int i=0;i<lev;i++){int mm=pm[i];Ccost+=cost[__builtin_popcount((unsigned)mm)];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;pd[x]++;}}
  if(Ccost+2>23)continue;
  scanstates++;
  int ps[11],MS=0;for(int i=0;i<lev;i++){int z=0,mm=pm[i];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;z+=pd[x];}ps[i]=z+5*__builtin_popcount((unsigned)pm[i]);MS=max(MS,z+5*__builtin_popcount((unsigned)pm[i]));}
  for(int sz=3;sz<=5;sz++){
   if(Ccost+cost[sz]>23)continue;
   for(uint16_t tm:cand[sz]){
    candidates++;
    bool bad=false;for(int i=0;i<lev;i++)if(__builtin_popcount((unsigned)(tm&pm[i]))>1){bad=true;break;}
    if(bad)continue;legalct++;
    int nd[13];memcpy(nd,pd,sizeof(nd));int mm=tm;while(mm){int x=__builtin_ctz(mm);mm&=mm-1;nd[x]++;}
    int nsig=0;mm=tm;while(mm){int x=__builtin_ctz(mm);mm&=mm-1;nsig+=nd[x];}
    bool hit=false;for(int i=0;i<lev;i++)if((tm&pm[i])&&ps[i]==MS){hit=true;break;}
    int wsig=nsig+5*sz;
    if(lev && wsig<MS+(hit?1:0))continue;
    // exact child-max secondary key sum(codeg^2), applied only after exact weighted-primary filter
    {
     uint16_t qlines[11];int qnk=lev+1;for(int z=0;z<lev;z++)qlines[z]=pm[z];qlines[lev]=tm;
     int qdeg[13]={},qcodeg[13]={};
     for(int z=0;z<qnk;z++){int mm=qlines[z];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;qdeg[x]++;}}
     for(int z=0;z<qnk;z++){
      int mm=qlines[z],sum=0,vv[5],nv=0;
      while(mm){int x=__builtin_ctz(mm);mm&=mm-1;vv[nv++]=x;sum+=qdeg[x];}
      for(int a=0;a<nv;a++)qcodeg[vv[a]]+=sum-qdeg[vv[a]];
     }
     auto qprim=[&](uint16_t m){int sz=__builtin_popcount((unsigned)m),ds=0;while(m){int x=__builtin_ctz(m);m&=m-1;ds+=qdeg[x];}return ds+5*sz;};
     auto qsec=[&](uint16_t m){int ss=0;while(m){int x=__builtin_ctz(m);m&=m-1;ss+=qcodeg[x]*qcodeg[x];}return ss;};
     int newprim=qprim(tm),maxprim=0,maxsec=0;
     for(int z=0;z<lev;z++)maxprim=max(maxprim,qprim(qlines[z]));
     if(newprim<maxprim){cerr<<"primary exact mismatch edge "<<edges<<"\n";return 1;}

     for(int z=0;z<lev;z++)if(qprim(qlines[z])==maxprim)maxsec=max(maxsec,qsec(qlines[z]));
     int newsec=qsec(tm);
     if(newprim==maxprim && newsec<maxsec)continue;
    }
    if(pos>=b.size()){cerr<<"stream underrun at edge "<<edges<<"\n";return 1;}
    uint8_t typ=b[pos++];edges++;if(typ>2){cerr<<"bad type "<<(int)typ<<" edge "<<edges-1<<"\n";return 1;}cnt[typ]++;
    uint16_t cm[11]={};for(int i=0;i<lev;i++)cm[i]=pm[i];cm[lev]=tm;sort(cm,cm+lev+1);
    if(typ==0){
     uint32_t child=nextdef++;
     if(child>=ns){cerr<<"too many definitions\n";return 1;}
     if(def[child]){cerr<<"duplicate definition "<<child<<"\n";return 1;}
     def[child]=1;lvl[child]=lev+1;copy(cm,cm+lev+1,rep[child].begin());
     int um=0;for(int z=0;z<lev+1;z++)um|=cm[z];int supp=__builtin_popcount((unsigned)um);
     if(lev+1>=6&&supp>=12){uint8_t kk=lev+1,zz=0;trout.write((char*)&child,4);trout.write((char*)&tno,4);trout.write((char*)&kk,1);trout.write((char*)&zz,1);trout.write((char*)cm,2*(lev+1));tno++;}
    }else{
     if(pos+3>b.size()){cerr<<"ref underrun\n";return 1;}uint32_t child=(unsigned char)b[pos]|((uint32_t)(unsigned char)b[pos+1]<<8)|((uint32_t)(unsigned char)b[pos+2]<<16);pos+=3;
     if(child>=nextdef||!def[child]){cerr<<"forward/undefined reference edge "<<edges-1<<" child "<<child<<" nextdef "<<nextdef<<"\n";return 1;}
     if(lvl[child]!=lev+1){cerr<<"bad reference level edge "<<edges-1<<"\n";return 1;}
     uint64_t perm=idperm;if(typ==2){if(pos+7>b.size()){cerr<<"perm underrun\n";return 1;}perm=0;for(int z=0;z<7;z++)perm|=(uint64_t)(unsigned char)b[pos+z]<<(8*z);pos+=7;}
     int mp[13];for(int x=0;x<13;x++)mp[x]=(perm>>(4*x))&15;
     vector<int> inv(13,-1);bool ok=true;for(int x=0;x<13;x++){if(mp[x]<0||mp[x]>=13||inv[mp[x]]>=0)ok=false;else inv[mp[x]]=x;}
     if(!ok){cerr<<"invalid permutation edge "<<edges-1<<"\n";return 1;}
     uint16_t mapped[11];for(int i=0;i<lev+1;i++){int om=0,mm=cm[i];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;om|=1<<mp[x];}mapped[i]=om;}
     sort(mapped,mapped+lev+1);uint16_t want[11];copy(rep[child].begin(),rep[child].begin()+lev+1,want);sort(want,want+lev+1);
     if(memcmp(mapped,want,(lev+1)*sizeof(uint16_t))){cerr<<"reference mismatch edge "<<edges-1<<" parent "<<pi<<" child "<<child<<"\n";return 1;}
    }
   }
  }
 }
 if(edges!=ne){cerr<<"edge count mismatch got "<<edges<<" header "<<ne<<"\n";return 1;}
 if(nextdef!=ns){cerr<<"nextdef mismatch "<<nextdef<<" ns "<<ns<<"\n";return 1;}
 if(pos!=b.size()){cerr<<"trailing bytes pos "<<pos<<" size "<<b.size()<<"\n";return 1;}
 array<uint32_t,12> got{};for(uint8_t x:lvl)if(x<12)got[x]++;
 if(got!=lc){cerr<<"levelcounts mismatch\n";return 1;}
 cerr<<"VALID states "<<ns<<" edges "<<edges<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" scanstates "<<scanstates<<" candidates "<<candidates<<" legal "<<legalct<<"\n";
 cout<<"VALID states "<<ns<<" edges "<<edges<<" types "<<cnt[0]<<","<<cnt[1]<<","<<cnt[2]<<" scanstates "<<scanstates<<" candidates "<<candidates<<" legal "<<legalct<<"\n";
}
