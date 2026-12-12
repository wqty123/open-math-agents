#include <bits/stdc++.h>
using namespace std;
static inline uint16_t transW(uint16_t m,uint64_t w){uint16_t r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<((w>>(5*x))&31);return r;}
struct Solver{
 array<int,6> R;array<int,6> S;int mp[13];bool usedv[13];int usedrows;
 bool rec(int i){
  if(i==6)return true;
  int rv=R[i];int vs[3],nv=0;for(int x=0;x<13;x++)if(rv>>x&1)vs[nv++]=x;
  for(int ti=0;ti<6;ti++)if(!(usedrows>>ti&1)){
   int tv=S[ti];int ws[3],nw=0;for(int x=0;x<13;x++)if(tv>>x&1)ws[nw++]=x;
   int perm[6]={0,1,2,0,2,1};
   // enumerate 6 bijections explicitly
   int ord[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
   for(auto &o:ord){
    int changes[3][2];bool ok=true;int nch=0;
    for(int a=0;a<3;a++){
     int x=vs[a],y=ws[o[a]];
     if(mp[x]>=0&&mp[x]!=y)ok=false;
     if(mp[x]<0&&usedv[y])ok=false;
     if(!ok)break;
     changes[nch][0]=x;changes[nch][1]=mp[x];nch++;
    }
    if(!ok)continue;
    // temporarily assign unassigned; detect duplicate target among newly assigned
    bool dup=false;
    for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)if(mp[vs[a]]<0&&mp[vs[b]]<0&&ws[o[a]]==ws[o[b]])dup=true;
    if(dup)continue;
    for(int a=0;a<3;a++){int x=vs[a],y=ws[o[a]];if(mp[x]<0){mp[x]=y;usedv[y]=true;}}
    usedrows|=1<<ti;
    if(rec(i+1))return true;
    usedrows&=~(1<<ti);
    for(int a=2;a>=0;a--){int x=vs[a];if(changes[a][1]<0){usedv[mp[x]]=false;mp[x]=-1;}}
   }
  }
  return false;
 }
 bool iso(array<int,6> r,array<int,6> s){
  R=r;S=s;fill(mp,mp+13,-1);fill(usedv,usedv+13,false);usedrows=0;return rec(0);
 }
};
int main(){
 ifstream fi("/tmp/internalstream/internal_rows.bin",ios::binary);vector<unsigned char>x((istreambuf_iterator<char>(fi)),{});int N=x.size()/23;
 array<int,6> R={7,56,73,448,1537,2065};
 Solver sol;vector<int> hits,total;
 for(int z=0;z<N;z++){
  int k=x[23*z];if(k!=6)continue;
  array<int,6> S{};int sup=0;for(int i=0;i<6;i++){uint16_t v;memcpy(&v,x.data()+23*z+1+2*i,2);S[i]=v;sup|=v;}
  if(__builtin_popcount(sup)<12)continue;
  total.push_back(z);
  if(sol.iso(R,S))hits.push_back(z);
 }
 cout<<"catalog K6 support12 tested "<<total.size()<<" orbit hits "<<hits.size();
 for(int z:hits)cout<<" "<<z;
 cout<<"\n";
 if(!hits.empty()){
  int z=hits[0];array<int,6> S{};for(int i=0;i<6;i++){uint16_t v;memcpy(&v,x.data()+23*z+1+2*i,2);S[i]=v;}
  Solver one;bool ok=one.iso(R,S);cout<<"first "<<z<<" ok "<<ok<<" map";for(int v=0;v<13;v++)cout<<" "<<one.mp[v];cout<<" rows";for(int m:R){int o=0;for(int v=0;v<13;v++)if(m>>v&1&&one.mp[v]>=0)o|=1<<one.mp[v];cout<<" "<<o;}cout<<" target";for(int m:S)cout<<" "<<m;cout<<"\n";
 }
 return 0;
}
