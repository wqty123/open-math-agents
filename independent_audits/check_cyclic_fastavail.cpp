#include <bits/stdc++.h>
using namespace std;
int trans(int m,array<int,13>&pi){int r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<pi[x];return r;}
// Optimized equivalent of cyclic availability:
// safe[x] bit c means partner z=(c-x mod 13) is x itself or a covered neighbor.
// Since c=(x+z) mod 13, initialize z=x color 2x and add color x+y for every covered pair {x,y}.
bool solveFast(const vector<int>&ms0,array<int,13>&p,uint64_t &packed){
 int k=ms0.size(),bs[11];for(int i=0;i<k;i++)bs[i]=trans(ms0[i],p);
 uint16_t safe[13]={};
 for(int x=0;x<13;x++)safe[x]=1<<((2*x)%13);
 for(int ii=0;ii<k;ii++){
  int vv[5],n=0,m=bs[ii];for(int x=0;x<13;x++)if(m>>x&1)vv[n++]=x;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
   int x=vv[a],y=vv[b];
   safe[x]|=1<<((x+y)%13);
   safe[y]|=1<<((x+y)%13);
  }
 }
 int av[11];
 for(int ii=0;ii<k;ii++){
  int a=8191,m=bs[ii];
  for(int x=0;x<13;x++)if(m>>x&1)a&=safe[x];
  av[ii]=a;if(!a)return false;
 }
 int ass[11];fill(ass,ass+k,-1);packed=0;
 for(int i=0;i<k;i++){
  int used=0;
  for(int j=0;j<k;j++)if(j!=i&&ass[j]>=0&&(bs[i]&bs[j]))used|=1<<ass[j];
  int aa=av[i]&~used;
  if(!aa)return false;
  ass[i]=__builtin_ctz((unsigned)(aa&-aa));
  packed|=(uint64_t)ass[i]<<(5*i);
 }
 return true;
}
int main(int argc,char**argv){
 string rowsf="/tmp/target_rows_qscm0006.bin",entf="/tmp/d13mcgreedy_orig_qscm_entries.bin";
 ifstream pin("/tmp/d13g1264_perms.bin",ios::binary);vector<array<int,13>> ps;
 while(pin){array<int,13> p{};for(auto &x:p){uint8_t z;pin.read((char*)&z,1);x=z;}if(pin)ps.push_back(p);}
 ifstream in(rowsf,ios::binary),ent(entf,ios::binary);
 uint64_t rows=0,ok=0;
 while(true){
  uint32_t gi,no;in.read((char*)&gi,4);if(!in)break;in.read((char*)&no,4);uint8_t k,res;in.read((char*)&k,1);in.read((char*)&res,1);
  vector<int> ms(k);for(auto&m:ms){uint16_t z;in.read((char*)&z,2);m=z;}
  uint16_t pi;uint64_t want;ent.read((char*)&pi,2);ent.read((char*)&want,8);
  uint64_t packed=0;if(!solveFast(ms,ps[pi],packed)){cerr<<"fast fail row "<<rows<<"\n";return 1;}
  if(packed!=want){cerr<<"mismatch row "<<rows<<" got "<<packed<<" want "<<want<<"\n";return 1;}
  rows++;ok++;
 }
 cout<<"VALID fastavail rows "<<rows<<" exact "<<ok<<"\n";
}
