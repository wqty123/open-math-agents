#include <bits/stdc++.h>
using namespace std;
static inline uint16_t applyperm(uint64_t p,uint16_t m){uint16_t r=0;for(int v=0;v<13;v++)if((m>>v)&1){int to=(p>>(4*v))&15;r|=1<<to;}return r;}
int main(){
 int NS=7256376;
 ifstream ef("/tmp/sicm0001_edges.bin",ios::binary);vector<unsigned char>e((istreambuf_iterator<char>(ef)),{});size_t ne=e.size()/24;
 vector<uint32_t> par(NS,0);vector<uint16_t> defcand(NS,0);vector<uint8_t> deftyp(NS,0);
 for(size_t z=0;z<ne;z++){unsigned char*p=e.data()+z*24;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);uint16_t ca;memcpy(&ca,p+8,2);uint8_t typ=p[10];if(typ==0){par[cid]=pid;defcand[cid]=ca;deftyp[cid]=1;}}
 vector<array<uint16_t,11>> rows(NS);vector<uint8_t> kk(NS,0);rows[0].fill(0);
 for(int cid=1;cid<NS;cid++){
  int p=par[cid];rows[cid].fill(0);kk[cid]=kk[p]+1;
  for(int i=0;i<kk[p];i++)rows[cid][i]=rows[p][i];
  rows[cid][kk[p]]=defcand[cid];sort(rows[cid].begin(),rows[cid].begin()+kk[cid]);
 }
 size_t bad0=0,bad1=0,badk=0;int printed=0;
 for(size_t z=0;z<ne;z++){
  unsigned char*p=e.data()+z*24;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);uint16_t ca;memcpy(&ca,p+8,2);uint8_t typ=p[10];
  uint32_t permlo;memcpy(&permlo,p+16,4);uint32_t permhi;memcpy(&permhi,p+20,4);uint64_t perm=permlo|(uint64_t(permhi)<<32);
  int k=kk[pid];if(kk[cid]!=k+1){badk++;continue;}
  array<uint16_t,11> a{};for(int i=0;i<k;i++)a[i]=typ==0?rows[pid][i]:applyperm(perm,rows[pid][i]);
  a[k]=typ==0?ca:applyperm(perm,ca);sort(a.begin(),a.begin()+k+1);
  bool ok=true;for(int i=0;i<=k;i++)if(a[i]!=rows[cid][i])ok=false;
  if(!ok){if(typ==0)bad0++;else bad1++;if(printed<3){printed++;cerr<<"bad z"<<z<<" typ"<<(int)typ<<" pid"<<pid<<" cid"<<cid<<" cand"<<ca<<" perm"<<hex<<perm<<dec<<" got";for(int i=0;i<=k;i++)cerr<<" "<<a[i];cerr<<" want";for(int i=0;i<=k;i++)cerr<<" "<<rows[cid][i];cerr<<"\n";}}
 }
 cerr<<"edges "<<ne<<" bad0 "<<bad0<<" bad1 "<<bad1<<" badk "<<badk<<"\n";
}
