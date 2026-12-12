#include <bits/stdc++.h>
using namespace std;
uint64_t transcode(uint64_t raw){uint64_t out=0;for(int i=0;i<13;i++){uint64_t d=(raw>>(4*i))&15;out|=d<<(5*i);}return out;}
int main(){
 ifstream in("/tmp/sicm0001.bin",ios::binary);vector<char> b((istreambuf_iterator<char>(in)),{});
 uint32_t ns,ne;memcpy(&ns,b.data()+8,4);memcpy(&ne,b.data()+12,4);
 vector<array<uint16_t,11>> rep(ns);vector<uint8_t> lvl(ns,255),def(ns,0);rep[0].fill(0);lvl[0]=0;def[0]=1;
 vector<uint16_t> cand[6];
 for(int sz=3;sz<=5;sz++){vector<int> cur(sz);function<void(int,int)> rec=[&](int z,int st){if(z==sz){int m=0;for(int x:cur)m|=1<<x;cand[sz].push_back(m);return;}for(int x=st;x<13;x++){cur[z]=x;rec(z+1,x+1);}};rec(0,0);}
 int cost[6]={0};cost[3]=2;cost[4]=5;cost[5]=9;size_t pos=64;uint32_t nextdef=1;uint64_t edges=0;uint64_t idperm=0;for(int x=0;x<13;x++)idperm|=(uint64_t)x<<(4*x);
 uint32_t parent31=UINT32_MAX;vector<tuple<uint16_t,uint8_t,uint32_t,uint64_t>> out;
 for(int lev=0;lev<=1;lev++){
  vector<uint32_t> curstates;for(uint32_t pi=0;pi<nextdef;pi++)if(lvl[pi]==lev)curstates.push_back(pi);
  uint32_t P=curstates.size();vector<array<uint16_t,11>> pms(P);vector<array<uint8_t,11>> pss(P);vector<uint8_t> msv(P),costv(P);
  for(uint32_t qpi=0;qpi<P;qpi++){
   uint32_t pi=curstates[qpi];auto pm=rep[pi];pms[qpi]=pm;int Ccost=0;
   for(int i=0;i<lev;i++){int mm=pm[i];Ccost+=cost[__builtin_popcount((unsigned)mm)];}
   costv[qpi]=Ccost;int MSZ=0;
   for(int i=0;i<lev;i++){int szl=__builtin_popcount((unsigned)pm[i]);MSZ=max(MSZ,szl);int ic=0;for(int j=0;j<lev;j++)if(i!=j&&(pm[i]&pm[j]))ic++;pss[qpi][i]=ic;}
   msv[qpi]=MSZ;
  }
  for(int sz=3;sz<=5;sz++)for(uint16_t tm:cand[sz])for(uint32_t qpi=0;qpi<P;qpi++){
   uint32_t pi=curstates[qpi];
   if(costv[qpi]+cost[sz]>23)continue;
   auto pm=pms[qpi];auto &psv=pss[qpi];int maxsz=msv[qpi];
   if(sz<maxsz)continue;
   bool bad=false;for(int i=0;i<lev;i++)if(__builtin_popcount((unsigned)(tm&pm[i]))>1){bad=true;break;}
   if(bad)continue;
   if(sz==maxsz){int candic=0,maxic=0;for(int i=0;i<lev;i++){bool inter=(tm&pm[i])!=0;if(inter)candic++;if(__builtin_popcount((unsigned)pm[i])==sz)maxic=max(maxic,(int)psv[i]+(inter?1:0));}if(candic<maxic)continue;}
   uint8_t typ=b[pos++];edges++;
   uint16_t cm[11]={};for(int i=0;i<lev;i++)cm[i]=pm[i];cm[lev]=tm;sort(cm,cm+lev+1);
   if(typ==0){
    uint32_t child=nextdef++;lvl[child]=lev+1;copy(cm,cm+lev+1,rep[child].begin());def[child]=1;
    if(lev==1&&pm[0]==31){parent31=pi;out.push_back({tm,typ,child,idperm});}
   }else{
    uint32_t child=(unsigned char)b[pos]|((uint32_t)(unsigned char)b[pos+1]<<8)|((uint32_t)(unsigned char)b[pos+2]<<16);pos+=3;
    uint64_t perm=idperm;if(typ==2){perm=0;for(int z=0;z<7;z++)perm|=(uint64_t)(unsigned char)b[pos+z]<<(8*z);pos+=7;}
    if(lev==1&&pm[0]==31){parent31=pi;out.push_back({tm,typ,child,perm});}
   }
  }
 }
 cerr<<"parent31 "<<parent31<<" out "<<out.size()<<" edges consumed "<<edges<<" pos"<<pos<<"\n";
 int z=0;for(auto [tm,typ,ch,raw]:out){
  cerr<<z++<<" cand"<<tm<<" typ"<<(int)typ<<" child"<<ch<<" posperm"<<hex<<transcode(raw)<<dec<<" rows";
  for(int i=0;i<2;i++)cerr<<" "<<rep[ch][i];
  cerr<<"\n";
 }
}
