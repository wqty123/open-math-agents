#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
static inline uint16_t transP(uint16_t m,const int*p){uint16_t r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<p[x];return r;}
int main(){
 ifstream tf("/tmp/target_rows_sicm0001.bin",ios::binary);tf.seekg(0,ios::end);size_t ts=tf.tellg();tf.seekg(0);vector<char> td(ts);tf.read(td.data(),ts);
 vector<array<uint16_t,11>> rows;vector<uint8_t> ks;rows.reserve(7200000);ks.reserve(7200000);size_t pos=0;
 while(pos<ts){uint32_t child,tno;uint8_t k,z;memcpy(&child,td.data()+pos,4);memcpy(&tno,td.data()+pos+4,4);k=td[pos+8];z=td[pos+9];pos+=10;array<uint16_t,11> ms{};memcpy(ms.data(),td.data()+pos,2*k);pos+=2*k;rows.push_back(ms);ks.push_back(k);}
 ifstream cf("/tmp/ranked_cyclic_perms_u64.bin",ios::binary);vector<uint64_t> cat(475);cf.read((char*)cat.data(),8*475);if(!cf){cerr<<"bad catalog read\n";return 2;}
 ifstream fi("/tmp/target_color_certificates_ranked_u64.bin",ios::binary);fi.seekg(0,ios::end);size_t fs=fi.tellg();fi.seekg(0);vector<char> cd(fs);fi.read(cd.data(),fs);if(fs!=rows.size()*8ull){cerr<<"bad cert size\n";return 2;}
 atomic<long long> bad{0};vector<int> reason(16,0);
 #pragma omp parallel for schedule(dynamic,256)
 for(long long z=0;z<(long long)rows.size();z++){
  uint64_t cert;memcpy(&cert,cd.data()+8*z,8);int pi=cert&511;int k=ks[z];int fail=0;
  if(pi>=(int)cat.size()||(cert>>(9+4*k))!=0)fail|=1;
  uint64_t pw=pi<(int)cat.size()?cat[pi]:0;int p[13],seen=0;
  for(int x=0;x<13;x++){p[x]=(pw>>(4*x))&15;if(p[x]>=13||(seen>>p[x]&1))fail|=2;seen|=1<<p[x];}
  uint16_t bs[11];int color[11];
  for(int i=0;i<k;i++){bs[i]=transP(rows[z][i],p);color[i]=(cert>>(9+4*i))&15;if(color[i]>=13)fail|=8;}
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if((bs[i]&bs[j])&&color[i]==color[j]){fail|=16;break;}
  for(int ii=0;ii<k;ii++){
   int c=color[ii];
   for(int x=0;x<13;x++)if(bs[ii]>>x&1){
    int zz=(c+13-x)%13;if(zz==x)continue;
    int pair=(1<<x)|(1<<zz);bool covered=false;
    for(int jj=0;jj<k;jj++)if((bs[jj]&pair)==pair){covered=true;break;}
    if(!covered){fail|=32;break;}
   }
   if(fail&32)break;
  }
  if(fail){bad++;int idx=__builtin_ctz((unsigned)fail);
   #pragma omp atomic update
   reason[idx]++;}
 }
 cout<<"validated ranked target rows "<<rows.size()<<" bad "<<bad.load()<<" reasons";for(int x:reason)cout<<" "<<x;cout<<"\n";
 return bad?1:0;
}
