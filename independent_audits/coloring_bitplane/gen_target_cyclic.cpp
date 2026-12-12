#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
static inline uint16_t transW(uint16_t m,uint64_t w){uint16_t r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<((w>>(5*x))&31);return r;}
static inline bool testone(const uint16_t *ms,int k,uint64_t w,int8_t outass[11]){
 uint16_t bs[11];for(int i=0;i<k;i++)bs[i]=transW(ms[i],w);
 uint16_t cov[13]={};
 for(int ii=0;ii<k;ii++){int m=bs[ii];int vs[5],nv=0;for(int x=0;x<13;x++)if(m>>x&1)vs[nv++]=x;for(int a=0;a<nv;a++)for(int b=a+1;b<nv;b++){cov[vs[a]]|=1<<vs[b];cov[vs[b]]|=1<<vs[a];}}
 uint16_t av[11];
 for(int ii=0;ii<k;ii++){int a=0,m=bs[ii];for(int c=0;c<13;c++){bool okc=true;for(int x=0;x<13;x++)if(m>>x&1){int z=(c+13-x)%13;if(z!=x&&!(cov[x]>>z&1)){okc=false;break;}}if(okc)a|=1<<c;}av[ii]=a;}
 int8_t ass[11];for(int i=0;i<k;i++)ass[i]=-1;
 for(int i=0;i<k;i++){int used=0;for(int j=0;j<k;j++)if(j!=i&&ass[j]>=0&&(bs[i]&bs[j]))used|=1<<ass[j];int aa=av[i]&~used;if(!aa)return false;ass[i]=__builtin_ctz((unsigned)(aa&-aa));}
 for(int i=0;i<k;i++)outass[i]=ass[i];
 return true;
}
int main(int argc,char**argv){
 int limit=argc>1?atoi(argv[1]):0;
 ifstream ci("/tmp/d13mp002_sicm_cyclic.bin",ios::binary);vector<char> cb((istreambuf_iterator<char>(ci)),{});uint32_t rowsn,np;memcpy(&rowsn,cb.data()+8,4);memcpy(&np,cb.data()+12,4);vector<uint64_t> ws(np);for(uint32_t i=0;i<np;i++)memcpy(&ws[i],cb.data()+16+8*i,8);
 ifstream tf("/tmp/target_rows_sicm0001.bin",ios::binary);tf.seekg(0,ios::end);size_t fs=tf.tellg();tf.seekg(0);vector<char> td(fs);tf.read(td.data(),fs);
 vector<array<uint16_t,11>> rows;vector<uint8_t> ks;rows.reserve(7200000);ks.reserve(7200000);size_t pos=0;
 while(pos<fs){uint32_t child,tno;uint8_t k,z;memcpy(&child,td.data()+pos,4);memcpy(&tno,td.data()+pos+4,4);k=td[pos+8];z=td[pos+9];pos+=10;array<uint16_t,11> ms{};memcpy(ms.data(),td.data()+pos,2*k);pos+=2*k;rows.push_back(ms);ks.push_back(k);}
 int N=rows.size();if(limit>0)N=min(N,limit);vector<uint16_t> hit(N,65535);vector<uint64_t> packed(N,0);atomic<int> fail{0};
 double st=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic,256)
 for(int z=0;z<N;z++){
  int k=ks[z];int8_t ass[11]={};
  for(uint32_t p=0;p<np;p++)if(testone(rows[z].data(),k,ws[p],ass)){
   hit[z]=p;uint64_t q=0;for(int ii=0;ii<k;ii++)q|=(uint64_t)(unsigned char)ass[ii]<<(5*ii);packed[z]=q;break;
  }
  if(hit[z]==65535)fail++;
 }
 double tm=omp_get_wtime()-st;long long sum=0;int mx=0,found=0;array<int,128> hist{};for(int z=0;z<N;z++)if(hit[z]!=65535){found++;sum+=hit[z];mx=max<int>(mx,hit[z]);if(hit[z]<128)hist[hit[z]]++;}
 cout<<"target cyclic tested "<<N<<" found "<<found<<" fail "<<fail.load()<<" maxperm "<<mx<<" mean "<<(found?(double)sum/found:0)<<" time "<<tm<<"\n";
 if(limit==0){ofstream po("/tmp/target_cyclic_certificates.bin",ios::binary);for(int z=0;z<N;z++){po.write((char*)&hit[z],2);po.write((char*)&packed[z],8);}cerr<<"wrote /tmp/target_cyclic_certificates.bin\n";}
 return fail?1:0;
}
