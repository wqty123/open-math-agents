#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
static inline uint16_t transW(uint16_t m,uint64_t w){uint16_t r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<((w>>(5*x))&31);return r;}
int main(){
 ifstream ci("/tmp/d13mp002_sicm_cyclic.bin",ios::binary);vector<char> cb((istreambuf_iterator<char>(ci)),{});uint32_t rowsn,np;memcpy(&rowsn,cb.data()+8,4);memcpy(&np,cb.data()+12,4);vector<uint64_t> ws(np);for(uint32_t i=0;i<np;i++)memcpy(&ws[i],cb.data()+16+8*i,8);
 ifstream tf("/tmp/target_rows_sicm0001.bin",ios::binary);tf.seekg(0,ios::end);size_t ts=tf.tellg();tf.seekg(0);vector<char> td(ts);tf.read(td.data(),ts);
 vector<array<uint16_t,11>> rows;vector<uint8_t> ks;rows.reserve(7200000);ks.reserve(7200000);size_t pos=0;
 while(pos<ts){uint32_t child,tno;uint8_t k,z;memcpy(&child,td.data()+pos,4);memcpy(&tno,td.data()+pos+4,4);k=td[pos+8];z=td[pos+9];pos+=10;array<uint16_t,11> ms{};memcpy(ms.data(),td.data()+pos,2*k);pos+=2*k;rows.push_back(ms);ks.push_back(k);}
 ifstream fi("/tmp/target_cyclic_certificates.bin",ios::binary);fi.seekg(0,ios::end);size_t fs=fi.tellg();fi.seekg(0);vector<char> cd(fs);fi.read(cd.data(),fs);
 if(fs!=rows.size()*10ull){cerr<<"size mismatch file "<<fs<<" expected "<<rows.size()*10ull<<"\n";return 2;}
 atomic<long long> bad{0};vector<int> reason(16,0);
 #pragma omp parallel for schedule(dynamic,256)
 for(long long z=0;z<(long long)rows.size();z++){
  uint16_t pi;uint64_t packed;memcpy(&pi,cd.data()+10*z,2);memcpy(&packed,cd.data()+10*z+2,8);
  int k=ks[z];int fail=0;if(pi>=np)fail|=1;uint64_t w=pi<np?ws[pi]:0;
  int seen=0;for(int x=0;x<13;x++){int v=(w>>(5*x))&31;if(v>=13||(seen>>v&1))fail|=2;seen|=1<<v;}
  uint16_t bs[11];int color[11];
  for(int i=0;i<k;i++){bs[i]=transW(rows[z][i],w);color[i]=(packed>>(5*i))&31;if(color[i]>=13)fail|=8;}
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if((bs[i]&bs[j])&&color[i]==color[j]){fail|=16;break;}
  for(int ii=0;ii<k;ii++){
   int c=color[ii];
   for(int x=0;x<13;x++)if(bs[ii]>>x&1){
    int zz=(c+13-x)%13;if(zz==x)continue;
    int pair=(1<<x)|(1<<zz);
    bool covered=false;for(int jj=0;jj<k;jj++)if((bs[jj]&pair)==pair){covered=true;break;}
    if(!covered){fail|=32;break;}
   }
   if(fail&32)break;
  }
  if(fail){bad++;int idx=__builtin_ctz((unsigned)fail);
    #pragma omp atomic update
    reason[idx]++;}
 }
 cout<<"validated target rows "<<rows.size()<<" bad "<<bad.load()<<" reasons";for(int x:reason)cout<<" "<<x;cout<<"\n";
 return bad?1:0;
}
