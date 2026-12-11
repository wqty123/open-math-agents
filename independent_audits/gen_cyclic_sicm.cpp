#include <bits/stdc++.h>
using namespace std;
int trans(int m,array<int,13>&pi){int r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<pi[x];return r;}
struct Solver{
 vector<int> bs;int av[11];int ass[11];int k;
 bool btidx(vector<int>&ord,int z){
  if(z==k)return true;int i=ord[z],used=0;
  for(int j=0;j<k;j++)if(j!=i&&ass[j]>=0&&(bs[i]&bs[j]))used|=1<<ass[j];
  int aa=av[i]&~used;
  while(aa){int lb=aa&-aa;int c=__builtin_ctz(lb);ass[i]=c;if(btidx(ord,z+1))return true;ass[i]=-1;aa-=lb;}
  return false;
 }
 bool solve(){
  vector<int> ord(k);iota(ord.begin(),ord.end(),0);
  fill(ass,ass+k,-1);
  for(int i:ord){
   int used=0;
   for(int j=0;j<k;j++)if(j!=i&&ass[j]>=0&&(bs[i]&bs[j]))used|=1<<ass[j];
   int aa=av[i]&~used;
   if(!aa)return false;
   ass[i]=__builtin_ctz((unsigned)(aa&-aa));
  }
  return true;
 }
};
bool solveRow(const vector<int>&ms,array<int,13>&p,int*assout){
 Solver s;s.k=ms.size();for(int m:ms)s.bs.push_back(trans(m,p));
 bool cov[13][13]={};
 for(int m:s.bs){int vs[5],n=0;for(int x=0;x<13;x++)if(m>>x&1)vs[n++]=x;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)cov[vs[a]][vs[b]]=cov[vs[b]][vs[a]]=1;}
 for(int ii=0;ii<s.k;ii++){
  int a=0,m=s.bs[ii];
  for(int c=0;c<13;c++){
   bool okc=true;
   for(int x=0;x<13;x++)if(m>>x&1){int z=(c-x)%13;if(z<0)z+=13;if(z!=x&&!cov[x][z]){okc=false;break;}}
   if(okc)a|=1<<c;
  }
  s.av[ii]=a;if(!a)return false;
 }
 if(!s.solve())return false;
 for(int i=0;i<s.k;i++)assout[i]=s.ass[i];
 return true;
}
int main(){
 ifstream pin("/tmp/d13g1264_perms.bin",ios::binary);vector<array<int,13>> ps;
 while(pin){array<int,13> p{};for(auto &x:p){uint8_t z;pin.read((char*)&z,1);x=z;}if(pin)ps.push_back(p);}
 ifstream in("/tmp/target_rows_sicm0001.bin",ios::binary);
 ofstream out("/tmp/d13mcgreedy_sicm_entries.bin",ios::binary);
 uint32_t rows=0,ok=0;uint64_t firsthist[1264]={};
 while(true){
  uint32_t gi,no;in.read((char*)&gi,4);if(!in)break;in.read((char*)&no,4);uint8_t k,res;in.read((char*)&k,1);in.read((char*)&res,1);
  vector<int> ms(k);for(auto&m:ms){uint16_t z;in.read((char*)&z,2);m=z;}
  int hit=-1,ass[11]={};
  for(int z=0;z<(int)ps.size()&&hit<0;z++)if(solveRow(ms,ps[z],ass))hit=z;
  if(hit<0){cerr<<"NO CYCLIC row "<<gi<<" ordinal "<<no<<"\n";return 1;}
  uint16_t h16=hit;uint64_t packed=0;for(int i=0;i<k;i++)packed|=(uint64_t)ass[i]<<(5*i);
  out.write((char*)&h16,2);out.write((char*)&packed,8);
  rows++;ok++;firsthist[hit]++;
  if(rows%1000000==0)cerr<<"at "<<rows<<"\n";
 }
 cerr<<"wrote rows "<<rows<<" ok "<<ok<<"\n";
 for(int i=0;i<1264;i++)if(firsthist[i])cerr<<i<<":"<<firsthist[i]<<" ";cerr<<"\n";
}
