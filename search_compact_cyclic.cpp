#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
static inline uint16_t transW(uint16_t m,uint64_t w){uint16_t r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<((w>>(5*x))&31);return r;}
int main(){
 ifstream ci("/tmp/d13mp002_sicm_cyclic.bin",ios::binary);vector<char> cb((istreambuf_iterator<char>(ci)),{});
 if(cb.size()<16||memcmp(cb.data(),"D13MP002",8)){cerr<<"bad magic\n";return 1;}
 uint32_t rowsn,np;memcpy(&rowsn,cb.data()+8,4);memcpy(&np,cb.data()+12,4);
 vector<uint64_t> ws(np);for(uint32_t i=0;i<np;i++)memcpy(&ws[i],cb.data()+16+8*i,8);
 const int NS=7256376;
 vector<uint32_t> par(NS);vector<uint16_t> cand(NS);
 ifstream pi("/tmp/dvfec_si_type0_parent.bin",ios::binary);pi.read((char*)par.data(),4*NS);
 ifstream cf("/tmp/dvfec_si_type0_cand.bin",ios::binary);cf.read((char*)cand.data(),2*NS);
 vector<uint8_t> dep(NS);for(int i=1;i<NS;i++)dep[i]=dep[par[i]]+1;
 vector<array<uint16_t,11>> rows(NS);
 for(int i=1;i<NS;i++){int p=par[i],k=dep[p];copy_n(rows[p].begin(),k,rows[i].begin());rows[i][k]=cand[i];sort(rows[i].begin(),rows[i].begin()+k+1);}
 vector<uint8_t> istarget(NS,0);int nt=0;
 for(int i=0;i<NS;i++)if(dep[i]>=6){int u=0;for(int j=0;j<dep[i];j++)u|=rows[i][j];if(__builtin_popcount((unsigned)u)>=12){istarget[i]=1;nt++;}}
 cerr<<"targets "<<nt<<" perms "<<np<<"\n";
 vector<uint16_t> trans((size_t)np*8192);
 #pragma omp parallel for schedule(static)
 for(uint32_t p=0;p<np;p++)for(int m=0;m<8192;m++)trans[(size_t)p*8192+m]=transW(m,ws[p]);
 vector<uint16_t> out(NS,65535);
 vector<uint32_t> tries(NS,0);
 atomic<long long> fail{0},done{0};
 auto testone=[&](const array<uint16_t,11>&ms,int k,uint32_t p)->bool{
  uint16_t bs[11];for(int i=0;i<k;i++)bs[i]=trans[(size_t)p*8192+ms[i]];
  uint16_t cov[13]={};
  for(int ii=0;ii<k;ii++){int m=bs[ii];int vs[5],nv=0;for(int x=0;x<13;x++)if(m>>x&1)vs[nv++]=x;for(int a=0;a<nv;a++)for(int b=a+1;b<nv;b++){cov[vs[a]]|=1<<vs[b];cov[vs[b]]|=1<<vs[a];}}
  uint16_t av[11];
  for(int ii=0;ii<k;ii++){
   int a=0,m=bs[ii];
   for(int c=0;c<13;c++){
    bool okc=true;
    for(int x=0;x<13;x++)if(m>>x&1){int z=(c+13-x)%13;if(z!=x&&!(cov[x]>>z&1)){okc=false;break;}}
    if(okc)a|=1<<c;
   }
   av[ii]=a;
  }
  int8_t ass[11];for(int i=0;i<k;i++)ass[i]=-1;
  for(int i=0;i<k;i++){
   int used=0;
   for(int j=0;j<k;j++)if(j!=i&&ass[j]>=0&&(bs[i]&bs[j]))used|=1<<ass[j];
   int aa=av[i]&~used;
   if(!aa)return false;
   ass[i]=__builtin_ctz((unsigned)(aa&-aa));
  }
  return true;
 };
 #pragma omp parallel for schedule(dynamic,256)
 for(int i=0;i<NS;i++){
  if(!istarget[i])continue;
  bool found=false;
  for(uint32_t p=0;p<np&&!found;p++){
   if(testone(rows[i],dep[i],p)){out[i]=p;found=true;}
  }
  if(!found)fail++;
  long long d=++done;
  if((d%100000)==0)cerr<<"done "<<d<<" fail "<<fail.load()<<"\n";
 }
 long long totaltr=0;uint32_t maxp=0;double sump=0;int cnt=0;
 for(int i=0;i<NS;i++)if(istarget[i]&&out[i]!=65535){sump+=out[i];maxp=max(maxp,(uint32_t)out[i]);cnt++;}
 cerr<<"DONE target "<<nt<<" found "<<cnt<<" fail "<<fail.load()<<" maxperm "<<maxp<<" meanperm "<<(cnt?sump/cnt:0)<<"\n";
 ofstream oo("/tmp/dvfec_compact_cyclic_permidx.bin",ios::binary);oo.write((char*)out.data(),2*NS);
 return fail?1:0;
}
