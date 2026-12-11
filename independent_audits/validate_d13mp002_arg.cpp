#include <bits/stdc++.h>
using namespace std;
int transW(int m,uint64_t w){int r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<((w>>(5*x))&31);return r;}
bool fits(const vector<int>&bs,int p){for(int u:bs)if(__builtin_popcount((unsigned)(p&u))>1)return false;return true;}
int main(int argc,char**argv){
 const char*cf=argc>1?argv[1]:"/tmp/d13mp002_qsig_cyclic.bin";
 ifstream cinp(cf,ios::binary);vector<char> cb((istreambuf_iterator<char>(cinp)),{});
 if(cb.size()<16||memcmp(cb.data(),"D13MP002",8)){cerr<<"bad magic\n";return 1;}
 uint32_t rowsn,np;memcpy(&rowsn,cb.data()+8,4);memcpy(&np,cb.data()+12,4);size_t pos=16;
 if(cb.size()<pos+8ULL*np){cerr<<"perm table underrun\n";return 1;}
 vector<uint64_t> ws(np);for(auto&w:ws){memcpy(&w,cb.data()+pos,8);pos+=8;}
 ifstream in(argc>2?argv[2]:"/tmp/target_rows_qs0006.bin",ios::binary);
 long long rows=0,valid=0,greedyfail=0;
 while(true){
  uint32_t gi,no;in.read((char*)&gi,4);if(!in)break;in.read((char*)&no,4);uint8_t k,res;in.read((char*)&k,1);in.read((char*)&res,1);
  vector<int> ms(k);for(auto&m:ms){uint16_t z;in.read((char*)&z,2);m=z;}
  if(pos>=cb.size()){cerr<<"entry underrun row "<<rows<<"\n";return 1;}
  uint32_t pi=(uint8_t)cb[pos++];
  if(pi==255){if(pos+2>cb.size()){cerr<<"escape underrun\n";return 1;}pi=(uint8_t)cb[pos]|((uint32_t)(uint8_t)cb[pos+1]<<8);pos+=2;}
  if(pi>=np){cerr<<"bad perm index row "<<gi<<"\n";return 1;}
  uint64_t w=ws[pi];
  // validate the table permutation entry at point of use in this independent audit
  int seen=0;for(int x=0;x<13;x++){int y=(w>>(5*x))&31;if(y>=13||((seen>>y)&1)){cerr<<"invalid permutation row "<<gi<<"\n";return 1;}seen|=1<<y;}
  vector<int> bs;for(int m:ms)bs.push_back(transW(m,w));
  bool cov[13][13]={};
  for(int m:bs){int vs[5],nv=0;for(int x=0;x<13;x++)if(m>>x&1)vs[nv++]=x;for(int a=0;a<nv;a++)for(int b=a+1;b<nv;b++)cov[vs[a]][vs[b]]=cov[vs[b]][vs[a]]=1;}
  int av[11]={};
  for(int ii=0;ii<k;ii++){
   int a=0,m=bs[ii];
   for(int c=0;c<13;c++){
    bool okc=true;
    for(int x=0;x<13;x++)if(m>>x&1){int z=(c+13-x)%13;if(z!=x&&!cov[x][z]){okc=false;break;}}
    if(okc)a|=1<<c;
   }
   av[ii]=a;
  }
  vector<int> ord(k);iota(ord.begin(),ord.end(),0);
  int ass[11];fill(ass,ass+k,-1);bool gok=true;
  for(int i:ord){
   int used=0;
   for(int j=0;j<k;j++)if(j!=i&&ass[j]>=0&&(bs[i]&bs[j]))used|=1<<ass[j];
   int aa=av[i]&~used;
   if(!aa){gok=false;break;}
   ass[i]=__builtin_ctz((unsigned)(aa&-aa));
  }
  if(!gok){greedyfail++;cerr<<"greedy oracle failed row "<<gi<<" ordinal "<<no<<" perm "<<pi<<"\n";return 1;}
  // independent exact modCert/termRow payload validation
  for(int i=0;i<k;i++){
   int ci=ass[i];
   for(int j=i+1;j<k;j++)if((bs[i]&bs[j])&&ci==ass[j]){cerr<<"large intersection conflict row "<<gi<<"\n";return 1;}
   for(int x=0;x<13;x++)if(bs[i]>>x&1){
    int z=(ci+13-x)%13;if(z==x)continue;
    int p=(1<<x)|(1<<z);
    if(fits(bs,p)){cerr<<"cyclic obstruction row "<<gi<<"\n";return 1;}
   }
  }
  rows++;valid++;
 }
 if(rows!=rowsn){cerr<<"row count mismatch got "<<rows<<" header "<<rowsn<<"\n";return 1;}
 if(pos!=cb.size()){cerr<<"trailing bytes pos "<<pos<<" size "<<cb.size()<<"\n";return 1;}
 cerr<<"VALID rows "<<rows<<" valid "<<valid<<" greedyfail "<<greedyfail<<"\n";
 cout<<"VALID rows "<<rows<<" valid "<<valid<<" greedyfail "<<greedyfail<<"\n";
}
