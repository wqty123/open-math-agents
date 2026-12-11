#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
static vector<array<int,13>> loadperms(){
 ifstream in("/tmp/d13g64_perms.bin",ios::binary);vector<array<int,13>> ps;
 for(int z=0;z<64;z++){unsigned char b[7];in.read((char*)b,7);array<int,13> q{};for(int x=0;x<13;x++){int bit=4*x,idx=bit/8,sh=bit%8;unsigned long long v=0;for(int j=0;j<7;j++)v|=(unsigned long long)b[j]<<(8*j);q[x]=(v>>(4*x))&15;}ps.push_back(q);}return ps;
}
int main(){
 auto perms=loadperms();
 ifstream in("/tmp/target_rows_stream0004.bin",ios::binary);vector<char> b((istreambuf_iterator<char>(in)),{});
 ifstream cin2("/tmp/d13g64_stream0004_codes6.bin",ios::binary);vector<unsigned char> cb((istreambuf_iterator<char>(cin2)),{});
 vector<uint16_t> allpairs;int pairidx[8192];fill(begin(pairidx),end(pairidx),-1);
 for(int m=0;m<(1<<13);m++)if(__builtin_popcount((unsigned)m)==2){pairidx[m]=allpairs.size();allpairs.push_back(m);}
 // fallback row data
 ifstream fi("/tmp/d13g64_stream0004_fallback.bin",ios::binary);uint32_t fc;fi.read((char*)&fc,4);unordered_map<uint32_t,pair<uint32_t,vector<unsigned char>>> fbmap;for(uint32_t z=0;z<fc;z++){uint32_t gi,no;uint8_t nb;fi.read((char*)&gi,4);fi.read((char*)&no,4);fi.read((char*)&nb,1);vector<unsigned char> cols(nb);fi.read((char*)cols.data(),nb);fbmap[no]={gi,cols};}
 size_t pos=0,N=7157240;int T=omp_get_max_threads();vector<unsigned long long> bad(T),good(T),fbc(T);
 // sequential parse, parallel validate batchwise simple: first load rows lightweight
 struct R{uint32_t gi,no;uint8_t k,code;uint16_t m[11];};vector<R> rows(N);
 for(size_t i=0;i<N;i++){
  R&r=rows[i];memcpy(&r.gi,b.data()+pos,4);memcpy(&r.no,b.data()+pos+4,4);r.k=b[pos+8];uint8_t orig=b[pos+9];pos+=10;memcpy(r.m,b.data()+pos,2*r.k);pos+=2*r.k;
  size_t bit=i*6;int c=0;for(int z=0;z<6;z++)c|=((cb[(bit+z)/8]>>((bit+z)%8))&1)<<z;r.code=c;
 }
 #pragma omp parallel for schedule(dynamic,1024)
 for(long long rr=0;rr<(long long)N;rr++){
  int tid=omp_get_thread_num();const R&r=rows[rr];
  if(r.code!=63){
   const auto&q=perms[r.code];uint16_t big[11];int nk=r.k;
   for(int i=0;i<nk;i++){int nm=0,m=r.m[i];while(m){int x=__builtin_ctz(m);m&=m-1;nm|=1<<q[x];}big[i]=nm;}
   sort(big,big+nk);uint64_t cov0=0,cov1=0;
   for(int i=0;i<nk;i++){int vv[5],nv=0,mm=big[i];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;vv[nv++]=x;}for(int a=0;a<nv;a++)for(int c=a+1;c<nv;c++){int pm=(1<<vv[a])|(1<<vv[c]),pi=pairidx[pm];if(pi<64)cov0|=1ULL<<pi;else cov1|=1ULL<<(pi-64);}}
   uint32_t vc[13]={};bool ok=true;
   auto step=[&](uint16_t m)->bool{unsigned forb=0;int mm=m;while(mm){int x=__builtin_ctz(mm);mm&=mm-1;forb|=vc[x];}unsigned av=(~forb)&8191;if(!av)return false;unsigned bit=av&-av;mm=m;while(mm){int x=__builtin_ctz(mm);mm&=mm-1;vc[x]|=bit;}return true;};
   for(int i=0;i<nk;i++)if(!step(big[i])){ok=false;break;}
   if(ok)for(uint16_t pm:allpairs){int pi=pairidx[pm];bool cov=(pi<64?(cov0>>pi):(cov1>>(pi-64)))&1;if(!cov&&!step(pm)){ok=false;break;}}
   if(ok)good[tid]++;else bad[tid]++;
  }else if(r.code==63){
   auto fbit=fbmap.find(r.no);if(fbit==fbmap.end()||fbit->second.first!=r.gi){bad[tid]++;continue;}const vector<unsigned char>&fcol=fbit->second.second;int fnb=fcol.size();
   uint16_t big[11];memcpy(big,r.m,2*r.k);sort(big,big+r.k);
   uint64_t cov0=0,cov1=0;
   for(int i=0;i<r.k;i++){int vv[5],nv=0,mm=big[i];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;vv[nv++]=x;}for(int a=0;a<nv;a++)for(int c=a+1;c<nv;c++){int pm=(1<<vv[a])|(1<<vv[c]),pi=pairidx[pm];if(pi<64)cov0|=1ULL<<pi;else cov1|=1ULL<<(pi-64);}}
   vector<uint16_t> blocks(big,big+r.k);for(uint16_t pm:allpairs){int pi=pairidx[pm];bool cov=(pi<64?(cov0>>pi):(cov1>>(pi-64)))&1;if(!cov)blocks.push_back(pm);}
   if(blocks.size()!=fnb){bad[tid]++;continue;}
   uint32_t vc[13]={};bool ok=true;
   for(int i=0;i<fnb;i++){int col=fcol[i];if(col>=13){ok=false;break;}int mm=blocks[i];while(mm){int x=__builtin_ctz(mm);mm&=mm-1;if(vc[x]&(1u<<col)){ok=false;break;}vc[x]|=1u<<col;}if(!ok)break;}
   if(ok){good[tid]++;fbc[tid]++;}else bad[tid]++;
  }else bad[tid]++;
 }
 unsigned long long g=0,badn=0,fb=0;for(int i=0;i<T;i++){g+=good[i];badn+=bad[i];fb+=fbc[i];}
 cout<<"rows "<<N<<" valid "<<g<<" invalid "<<badn<<" fallback_valid "<<fb<<"\n";
}
