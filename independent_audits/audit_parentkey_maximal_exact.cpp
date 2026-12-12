#include <bits/stdc++.h>
using namespace std;using u64=unsigned long long;
struct Key{uint32_t hi;u64 lo;bool operator<(const Key&o)const{return hi<o.hi||(hi==o.hi&&lo<o.lo);}bool operator==(const Key&o)const{return hi==o.hi&&lo==o.lo;}};
static inline u64 vp(u64 x){return x*x+1234577ULL*x+891011ULL;}
static inline u64 ep(u64 x){return x*x+314159ULL*x+271828ULL;}
static inline u64 fv(u64 x){return x*x+161803ULL*x;}
static inline u64 fe(u64 x){return 3*(x*x)+891011ULL*x;}
Key modkeyv(const vector<uint16_t>& ms){
 int K=ms.size();int deg[13]={},incid[13][11],in[13]={},sz[11],ev[11][5];unsigned un=0;
 for(int i=0;i<K;i++){int m=ms[i];un|=m;sz[i]=__builtin_popcount(m);int z=0;for(int v=0;v<13;v++)if((m>>v)&1){deg[v]++;incid[v][in[v]++]=i;ev[i][z++]=v;}}
 u64 vc[13],ec[11],nv[13],ne[11];
 for(int v=0;v<13;v++){int n3=0,n4=0,n5=0;for(int j=0;j<in[v];j++){int z=sz[incid[v][j]];if(z==3)n3++;else if(z==4)n4++;else if(z==5)n5++;}vc[v]=deg[v]+12*n3+144*n4+1728*n5;}
 for(int i=0;i<K;i++)ec[i]=sz[i];
 for(int r=0;r<2;r++){
  for(int v=0;v<13;v++){u64 h=vc[v];for(int j=0;j<in[v];j++)h+=vp(ec[incid[v][j]]);nv[v]=h;}
  for(int i=0;i<K;i++){u64 h=ec[i];for(int j=0;j<sz[i];j++)h+=ep(vc[ev[i][j]]);ne[i]=h;}
  memcpy(vc,nv,sizeof vc);memcpy(ec,ne,sizeof ec);
 }
 int supp=__builtin_popcount(un);u64 low=K+13ULL*supp;for(int v=0;v<13;v++)low+=fv(vc[v]);for(int i=0;i<K;i++)low+=fe(ec[i]);
 return {(uint32_t)(supp*16+K),low};
}
Key modkeyarr(const array<uint16_t,11>& ms,int K){vector<uint16_t> v(ms.begin(),ms.begin()+K);return modkeyv(v);}
int main(){
 const int NS=7256376;
 ifstream ef("/tmp/sicm0001_edges.bin",ios::binary);vector<unsigned char>e((istreambuf_iterator<char>(ef)),{});size_t ne=e.size()/24;
 vector<uint32_t> par(NS,0);vector<uint16_t> defcand(NS,0);
 for(size_t z=0;z<ne;z++){auto p=e.data()+z*24;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);uint16_t ca;memcpy(&ca,p+8,2);if(p[10]==0){par[cid]=pid;defcand[cid]=ca;}}
 vector<array<uint16_t,11>> rows(NS);vector<uint8_t> kk(NS,0);rows[0].fill(0);
 for(int cid=1;cid<NS;cid++){int p=par[cid];rows[cid].fill(0);kk[cid]=kk[p]+1;for(int i=0;i<kk[p];i++)rows[cid][i]=rows[p][i];rows[cid][kk[p]]=defcand[cid];sort(rows[cid].begin(),rows[cid].begin()+kk[cid]);}
 vector<Key> pkey(NS);for(int i=0;i<NS;i++)pkey[i]=modkeyarr(rows[i],kk[i]);
 vector<char> istarget(NS,0);size_t tr=0;
 ifstream f("/tmp/target_rows_sicm0001.bin",ios::binary);
 while(1){uint32_t gi,ord;unsigned char kk2,res;f.read((char*)&gi,4);f.read((char*)&ord,4);f.read((char*)&kk2,1);f.read((char*)&res,1);if(!f)break;int K=kk2;uint16_t ms[11];f.read((char*)ms,2*K);if(gi<NS){istarget[gi]=1;tr++;}}
 vector<pair<uint32_t,uint32_t>> cp;
 for(size_t z=0;z<ne;z++){auto p=e.data()+z*24;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);if(cid<NS&&istarget[cid])cp.push_back({cid,pid});}
 sort(cp.begin(),cp.end());cp.erase(unique(cp.begin(),cp.end()),cp.end());size_t pos=0,bad=0,rows2=0,badmiss=0,badextra=0;
 f.clear();f.seekg(0);
 while(1){uint32_t gi,ord;unsigned char kr,res;f.read((char*)&gi,4);f.read((char*)&ord,4);f.read((char*)&kr,1);f.read((char*)&res,1);if(!f)break;int K=kr;uint16_t arr[11];f.read((char*)arr,2*K);rows2++;
  vector<uint16_t> ms(arr,arr+K);int mxsz=0,sz[11],ic[11]={};for(int i=0;i<K;i++){sz[i]=__builtin_popcount(ms[i]);mxsz=max(mxsz,sz[i]);}
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(i!=j&&(ms[i]&ms[j]))ic[i]++;
  int best=-1;for(int i=0;i<K;i++)if(sz[i]==mxsz)best=max(best,ic[i]);
  vector<Key> want;
  for(int i=0;i<K;i++)if(sz[i]==mxsz&&ic[i]==best){vector<uint16_t> pm;for(int j=0;j<K;j++)if(j!=i)pm.push_back(ms[j]);Key k=modkeyv(pm);if(find(want.begin(),want.end(),k)==want.end())want.push_back(k);}
  sort(want.begin(),want.end());
  vector<Key> got;while(pos<cp.size()&&cp[pos].first==gi){Key k=pkey[cp[pos].second];if(find(got.begin(),got.end(),k)==got.end())got.push_back(k);pos++;}sort(got.begin(),got.end());
  if(got!=want){bad++;if(got.size()<want.size())badmiss++;else badextra++;if(bad<=3){cerr<<"bad gi"<<gi<<" got"<<got.size()<<" want"<<want.size()<<"\n";}}
 }
 cerr<<"rows "<<rows2<<" parentKeyExact "<<rows2-bad<<" bad "<<bad<<" badmiss "<<badmiss<<" badextra "<<badextra<<"\n";
}
