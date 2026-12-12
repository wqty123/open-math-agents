#include <bits/stdc++.h>
using namespace std;
struct TE{unsigned p;unsigned short cand;unsigned char childcost,support,k,maxsz,dense;};
using Key=array<unsigned long long,3>;
struct KH{size_t operator()(Key const&k)const noexcept{return (size_t)(k[0]^(k[0]>>29)^((k[1]<<7)|(k[1]>>57))^((k[2]<<21)|(k[2]>>43)));}};
static Key packrow(const uint16_t *ms,int k){
 Key out{0,0,0};
 for(int i=0;i<11;i++){
  unsigned long long v=i<k?ms[i]:0;
  int pos=i*13,word=pos/64,off=pos%64;
  out[word]|=v<<off;
  if(off+13>64)out[word+1]|=v>>(64-off);
 }
 out[2]^=(unsigned long long)k<<62;
 return out;
}
int main(){
 ifstream tf("/tmp/target_rows_sicm0001.bin",ios::binary);tf.seekg(0,ios::end);size_t fs=tf.tellg();tf.seekg(0);vector<char> td(fs);tf.read(td.data(),fs);
 unordered_map<Key,array<uint32_t,2>,KH> targ;targ.reserve(8000000);
 size_t pos=0;uint32_t recs=0;array<uint32_t,12> khist{};
 while(pos<fs){
  if(pos+10>fs){cerr<<"truncated header\n";return 2;}
  uint32_t child,tno;uint8_t k,z;memcpy(&child,td.data()+pos,4);memcpy(&tno,td.data()+pos+4,4);k=td[pos+8];z=td[pos+9];pos+=10;
  if(k>11||pos+2ull*k>fs){cerr<<"bad k/truncated row at "<<recs<<"\n";return 2;}
  uint16_t ms[11]={};memcpy(ms,td.data()+pos,2*k);pos+=2*k;
  Key key=packrow(ms,k);
  targ[key]={child,tno};recs++;if(k<12)khist[k]++;
 }
 cerr<<"target records "<<recs<<" end "<<pos<<" size "<<fs<<" khist";for(int i=0;i<12;i++)if(khist[i])cerr<<" k"<<i<<":"<<khist[i];cerr<<"\n";

 ifstream si("/tmp/internalstream/full_scanstream_internal.bin",ios::binary);vector<char> sb((istreambuf_iterator<char>(si)),{});size_t sp=4;const int N=1147086;
 vector<array<uint16_t,11>> rows(N);vector<uint8_t> dep(N);vector<uint32_t> par(N,0xffffffff);vector<uint16_t> dc(N);
 for(int z=0;z<N;z++){
  uint32_t cnt;memcpy(&cnt,sb.data()+sp+6,4);sp+=10;
  for(uint32_t q=0;q<cnt;q++){
   char *r=sb.data()+sp+24*q;uint8_t typ=r[6];if(typ==0){uint16_t ca;memcpy(&ca,r+4,2);uint32_t tg;memcpy(&tg,r+8,4);if(tg<N){par[tg]=z;dc[tg]=ca;dep[tg]=dep[z]+1;}}
  }
  sp+=24ull*cnt;
 }
 for(int i=1;i<N;i++)if(par[i]!=0xffffffff){int p=par[i],k=dep[p];copy_n(rows[p].begin(),k,rows[i].begin());rows[i][k]=dc[i];sort(rows[i].begin(),rows[i].begin()+k+1);}

 ifstream ti("/tmp/internalstream/terminal_edges_internal.bin",ios::binary);ti.seekg(4);unordered_map<Key,array<uint32_t,2>,KH> covered;covered.reserve(8000000);uint64_t total=0,dense=0;uint8_t kth[12]={};
 while(true){TE e;ti.read((char*)&e,sizeof(e));if(!ti)break;total++;if(!e.dense)continue;dense++;
  int d=dep[e.p];int k=d+1;if(k<0||k>11){cerr<<"bad term k\n";return 2;}array<uint16_t,11> ms{};copy_n(rows[e.p].begin(),d,ms.begin());ms[d]=e.cand;sort(ms.begin(),ms.begin()+k);
  auto it=targ.find(packrow(ms.data(),k));if(it!=targ.end())covered[it->first]=it->second;
 }
 cerr<<"terminal edges total "<<total<<" dense "<<dense<<" unique covered target rows "<<covered.size()<<" of "<<targ.size()<<"\n";
 cout<<"COVERAGE covered "<<covered.size()<<" target "<<targ.size()<<" missing "<<(targ.size()-covered.size())<<" denseEdges "<<dense<<"\n";
 if(covered.size()!=targ.size())return 1;
 return 0;
}
