#include <bits/stdc++.h>
using namespace std;
static inline uint16_t transW(uint16_t m,uint64_t w){uint16_t r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<((w>>(5*x))&31);return r;}
bool fits(const vector<int>&bs,int p){for(int u:bs)if(__builtin_popcount((unsigned)(p&u))>1)return false;return true;}
int main(){
 ifstream ci("/tmp/d13mp002_sicm_cyclic.bin",ios::binary);vector<char> cb((istreambuf_iterator<char>(ci)),{});
 uint32_t rowsn,np;memcpy(&rowsn,cb.data()+8,4);memcpy(&np,cb.data()+12,4);vector<uint64_t> ws(np);for(uint32_t i=0;i<np;i++)memcpy(&ws[i],cb.data()+16+8*i,8);
 const int NS=7256376;vector<uint32_t> par(NS);vector<uint16_t> cand(NS),perm(NS);
 ifstream pi("/tmp/dvfec_si_type0_parent.bin",ios::binary);pi.read((char*)par.data(),4*NS);
 ifstream cf("/tmp/dvfec_si_type0_cand.bin",ios::binary);cf.read((char*)cand.data(),2*NS);
 ifstream pf("/tmp/dvfec_compact_cyclic_permidx.bin",ios::binary);pf.read((char*)perm.data(),2*NS);
 vector<uint8_t> dep(NS);for(int i=1;i<NS;i++)dep[i]=dep[par[i]]+1;
 vector<array<uint16_t,11>> rows(NS);for(int i=1;i<NS;i++){int p=par[i],k=dep[p];copy_n(rows[p].begin(),k,rows[i].begin());rows[i][k]=cand[i];sort(rows[i].begin(),rows[i].begin()+k+1);}
 long long target=0,valid=0;int maxp=0;
 for(int i=0;i<NS;i++){
  if(dep[i]<6)continue;int um=0;for(int j=0;j<dep[i];j++)um|=rows[i][j];if(__builtin_popcount((unsigned)um)<12)continue;
  target++;int k=dep[i],pi2=perm[i];if(pi2>=(int)np){cerr<<"bad index state "<<i<<"\n";return 1;}maxp=max(maxp,pi2);
  uint64_t w=ws[pi2];int seen=0;for(int x=0;x<13;x++){int y=(w>>(5*x))&31;if(y>=13||((seen>>y)&1)){cerr<<"bad perm\n";return 1;}seen|=1<<y;}
  vector<int> ms,bs;for(int j=0;j<k;j++){ms.push_back(rows[i][j]);bs.push_back(transW(rows[i][j],w));}
  bool cov[13][13]={};for(int m:bs){int vs[5],nv=0;for(int x=0;x<13;x++)if(m>>x&1)vs[nv++]=x;for(int a=0;a<nv;a++)for(int b=a+1;b<nv;b++)cov[vs[a]][vs[b]]=cov[vs[b]][vs[a]]=1;}
  int av[11]={};for(int ii=0;ii<k;ii++){int a=0,m=bs[ii];for(int c=0;c<13;c++){bool okc=true;for(int x=0;x<13;x++)if(m>>x&1){int z=(c+13-x)%13;if(z!=x&&!cov[x][z]){okc=false;break;}}if(okc)a|=1<<c;}av[ii]=a;}
  int ass[11];fill(ass,ass+k,-1);
  for(int ii=0;ii<k;ii++){int used=0;for(int j=0;j<k;j++)if(j!=ii&&ass[j]>=0&&(bs[ii]&bs[j]))used|=1<<ass[j];int aa=av[ii]&~used;if(!aa){cerr<<"greedy fail state "<<i<<"\n";return 1;}ass[ii]=__builtin_ctz((unsigned)(aa&-aa));}
  for(int ii=0;ii<k;ii++){
   int ci2=ass[ii];
   for(int j=ii+1;j<k;j++)if((bs[ii]&bs[j])&&ci2==ass[j]){cerr<<"large conflict state "<<i<<"\n";return 1;}
   for(int x=0;x<13;x++)if(bs[ii]>>x&1){int z=(ci2+13-x)%13;if(z==x)continue;int p=(1<<x)|(1<<z);if(fits(bs,p)){cerr<<"cyclic obstruction state "<<i<<"\n";return 1;}}
  }
  valid++;
 }
 cout<<"VALID compact rows target "<<target<<" valid "<<valid<<" maxperm "<<maxp<<"\n";
 return target==valid&&target==7157240?0:1;
}
