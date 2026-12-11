#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 string path=argc>1?argv[1]:"/tmp/dvfec_sizeinter.bin";
 ifstream in(path,ios::binary);vector<char> b((istreambuf_iterator<char>(in)),{});
 if(b.size()<9||memcmp(b.data(),"DVFECSI01",9)){cerr<<"bad magic\n";return 1;}
 vector<uint16_t> cand[6];
 for(int sz=3;sz<=5;sz++){vector<int> cur(sz);function<void(int,int)> rec=[&](int z,int st){if(z==sz){int m=0;for(int x:cur)m|=1<<x;cand[sz].push_back(m);return;}for(int x=st;x<13;x++){cur[z]=x;rec(z+1,x+1);}};rec(0,0);}
 int cost[6]={0};cost[3]=2;cost[4]=5;cost[5]=9;
 vector<array<uint16_t,11>> rep(7256376);vector<uint8_t> lvl(7256376,255),def(7256376,0);
 rep[0].fill(0);lvl[0]=0;def[0]=1;uint32_t nextdef=1;size_t pos=9;
 unsigned long long edges=0,defs=0,refs=0,bad=0,candidates=0,legalct=0;
 array<uint32_t,12> lcnt{};lcnt[0]=1;
 for(int lev=0;lev<=10;lev++){
  vector<uint32_t> cur;for(uint32_t i=0;i<nextdef;i++)if(lvl[i]==lev)cur.push_back(i);
  for(uint32_t pi:cur){
   auto pm=rep[pi];int Ccost=0,maxsz=0;uint8_t icnt[11]={};
   for(int i=0;i<lev;i++){int szl=__builtin_popcount((unsigned)pm[i]);maxsz=max(maxsz,szl);Ccost+=cost[szl];for(int j=0;j<i;j++)if(pm[i]&pm[j]){icnt[i]++;icnt[j]++;}}
   for(int sz=3;sz<=5;sz++){
    if(Ccost+cost[sz]>23)continue;
    if(sz<maxsz)continue;
    for(uint16_t tm:cand[sz]){
     candidates++;
     bool ill=false;for(int i=0;i<lev;i++)if(__builtin_popcount((unsigned)(tm&pm[i]))>1){ill=true;break;}
     if(ill)continue;legalct++;
     if(sz==maxsz){
      int candic=0,maxic=0;
      for(int i=0;i<lev;i++){
       bool inter=(tm&pm[i])!=0;if(inter)candic++;
       if(__builtin_popcount((unsigned)pm[i])==sz)maxic=max(maxic,(int)icnt[i]+(inter?1:0));
      }
      if(candic<maxic)continue;
     }
     if(pos>=b.size()){cerr<<"underrun lev "<<lev<<" parent "<<pi<<"\n";return 1;}
     uint8_t typ=b[pos++];edges++;
     uint16_t cm[11]={};for(int i=0;i<lev;i++)cm[i]=pm[i];cm[lev]=tm;sort(cm,cm+lev+1);
     if(typ==0){
      uint32_t child=nextdef++;defs++;if(child>=rep.size()||def[child]){cerr<<"bad def\n";return 1;}
      def[child]=1;lvl[child]=lev+1;copy(cm,cm+lev+1,rep[child].begin());lcnt[lev+1]++;
     }else if(typ==1){
      if(pos+12>b.size()){cerr<<"ref underrun\n";return 1;}
      uint32_t child=(uint8_t)b[pos]|((uint32_t)(uint8_t)b[pos+1]<<8)|((uint32_t)(uint8_t)b[pos+2]<<16)|((uint32_t)(uint8_t)b[pos+3]<<24);pos+=4;
      uint64_t perm=0;for(int z=0;z<8;z++)perm|=(uint64_t)(uint8_t)b[pos+z]<<(8*z);pos+=8;refs++;
      if(child>=nextdef||!def[child]||lvl[child]!=lev+1){cerr<<"bad ref edge "<<edges-1<<" child "<<child<<"\n";bad++;continue;}
      int mp[13];vector<int> inv(13,-1);bool ok=true;
      for(int x=0;x<13;x++){mp[x]=(perm>>(4*x))&15;if(mp[x]>=13||inv[mp[x]]>=0)ok=false;else inv[mp[x]]=x;}
      uint16_t mapped[11];for(int i=0;i<lev+1;i++){int om=0,mm=cm[i];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;om|=1<<mp[x];}mapped[i]=om;}
      sort(mapped,mapped+lev+1);uint16_t want[11]={};copy(rep[child].begin(),rep[child].begin()+lev+1,want);sort(want,want+lev+1);
      if(!ok||memcmp(mapped,want,(lev+1)*sizeof(uint16_t))){cerr<<"ref mismatch edge "<<edges-1<<" child "<<child<<"\n";bad++;}
     }else{cerr<<"bad type "<<(int)typ<<" edge "<<edges-1<<"\n";return 1;}
    }
   }
  }
 }
 cout<<"DONE states "<<nextdef<<" trans "<<edges<<" defs "<<defs<<" refs "<<refs<<" bad "<<bad<<" extra "<<(b.size()-pos)<<" candidates "<<candidates<<" legal "<<legalct<<"\n";
 for(int i=1;i<=11;i++)cout<<"L"<<i<<" "<<lcnt[i]<<"\n";
 return (bad||pos!=b.size()||nextdef!=7256376||edges!=12664768)?1:0;
}
