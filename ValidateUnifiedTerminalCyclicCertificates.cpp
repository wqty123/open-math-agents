#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
static inline uint16_t transW(uint16_t m,uint64_t w){uint16_t r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<((w>>(5*x))&31);return r;}
struct TE{unsigned p;unsigned short cand;unsigned char childcost,support,k,maxsz,dense;};
int main(){
 ifstream ci("/tmp/d13mp002_sicm_cyclic.bin",ios::binary);vector<char> cb((istreambuf_iterator<char>(ci)),{});uint32_t rowsn,np;memcpy(&rowsn,cb.data()+8,4);memcpy(&np,cb.data()+12,4);vector<uint64_t> ws(np);for(uint32_t i=0;i<np;i++)memcpy(&ws[i],cb.data()+16+8*i,8);
 ifstream si("/tmp/internalstream/full_scanstream_internal.bin",ios::binary);vector<char> sb((istreambuf_iterator<char>(si)),{});size_t pos=4;const int N=1147086;vector<array<uint16_t,11>> rows(N);vector<uint8_t> dep(N);vector<uint32_t> par(N,0xffffffff);vector<uint16_t> dc(N);
 for(int z=0;z<N;z++){
  uint32_t cnt;memcpy(&cnt,sb.data()+pos+6,4);pos+=10;
  for(uint32_t q=0;q<cnt;q++){
   char *r=sb.data()+pos+24*q;uint8_t typ=r[6];if(typ==0){uint16_t ca;memcpy(&ca,r+4,2);uint32_t tg;memcpy(&tg,r+8,4);if(tg<N){par[tg]=z;dc[tg]=ca;dep[tg]=dep[z]+1;}}
  }
  pos+=24ull*cnt;
 }
 for(int i=1;i<N;i++)if(par[i]!=0xffffffff){int p=par[i],k=dep[p];copy_n(rows[p].begin(),k,rows[i].begin());rows[i][k]=dc[i];sort(rows[i].begin(),rows[i].begin()+k+1);}
 ifstream ti("/tmp/internalstream/terminal_edges_internal.bin",ios::binary);ti.seekg(4);vector<TE> tes;while(true){TE e;ti.read((char*)&e,sizeof(e));if(!ti)break;if(e.dense)tes.push_back(e);}
 ifstream fi("/tmp/unified_terminal_cyclic_certificates.bin",ios::binary);fi.seekg(0,ios::end);size_t fs=fi.tellg();fi.seekg(0);vector<char> cd(fs);fi.read(cd.data(),fs);
 if(fs!=tes.size()*10ull){cerr<<"size mismatch file "<<fs<<" expected "<<tes.size()*10ull<<"\n";return 2;}
 atomic<long long> bad{0};vector<int> reason(16,0);
 auto fitsmask=[&](const uint16_t *bs,int k,int p){
  for(int i=0;i<k;i++)if(__builtin_popcount((unsigned)(bs[i]&p))>=2)return false;return true;
 };
 #pragma omp parallel for schedule(dynamic,256)
 for(long long z=0;z<(long long)tes.size();z++){
  TE e=tes[z];uint16_t pi;uint64_t packed;memcpy(&pi,cd.data()+10*z,2);memcpy(&packed,cd.data()+10*z+2,8);
  int fail=0;
  if(pi>=np)fail|=1;
  int d=dep[e.p];int k=d+1;array<uint16_t,11> ms{};copy_n(rows[e.p].begin(),d,ms.begin());ms[d]=e.cand;sort(ms.begin(),ms.begin()+k);
  uint64_t w=pi<np?ws[pi]:0;
  // permOK: each 5-bit lane <13 and distinct
  int seen=0;
  for(int x=0;x<13&&!fail;x++){int v=(w>>(5*x))&31;if(v>=13||(seen>>v&1))fail|=2;seen|=1<<v;}
  uint16_t bs[11];int color[11];
  for(int i=0;i<k;i++){
   if(!fail&&ms[i]>=8192)fail|=4;
   bs[i]=transW(ms[i],w);
   color[i]=(packed>>(5*i))&31;
   if(color[i]>=13)fail|=8;
  }
  // largeCert: intersecting rows must have distinct colors
  for(int i=0;i<k&&!fail;i++)for(int j=i+1;j<k;j++)if((bs[i]&bs[j])&&color[i]==color[j]){fail|=16;break;}
  // noLargeModCert with empty ov
  for(int ii=0;ii<k&&!fail;ii++){
   int c=color[ii];
   for(int x=0;x<13;x++)if(bs[ii]>>x&1){
    int zz=(c+13-x)%13;if(zz==x)continue;
    int pair=(1<<x)|(1<<zz);
    if(fitsmask(bs,k,pair)){fail|=32;break;}
   }
  }
  if(fail){bad++;int idx=__builtin_ctz((unsigned)fail);
    #pragma omp atomic update
    reason[idx]++;}
 }
 cout<<"validated "<<tes.size()<<" bad "<<bad.load()<<" reasons";for(int x:reason)cout<<" "<<x;cout<<"\n";
 return bad?1:0;
}
