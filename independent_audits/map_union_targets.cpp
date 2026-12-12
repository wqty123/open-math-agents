#include <bits/stdc++.h>
using namespace std;struct TE{unsigned p;unsigned short cand;unsigned char childcost,support,k,maxsz,dense;};using Key=array<unsigned long long,3>;struct KH{size_t operator()(Key const&k)const noexcept{return (size_t)(k[0]^(k[0]>>29)^((k[1]<<7)|(k[1]>>57))^((k[2]<<21)|(k[2]>>43)));}};
static Key packrow(const uint16_t*ms,int k){Key out{0,0,0};for(int i=0;i<11;i++){unsigned long long v=i<k?ms[i]:0;int pos=i*13,word=pos/64,off=pos%64;out[word]|=v<<off;if(off+13>64)out[word+1]|=v>>(64-off);}out[2]^=(unsigned long long)k<<62;return out;}
int main(){
 ifstream tf("/tmp/target_rows_sicm0001.bin",ios::binary);tf.seekg(0,ios::end);size_t fs=tf.tellg();tf.seekg(0);vector<char> td(fs);tf.read(td.data(),fs);unordered_map<Key,array<uint32_t,2>,KH> targ;targ.reserve(8000000);size_t pos=0;while(pos<fs){uint32_t child,tno;uint8_t k,z;memcpy(&child,td.data()+pos,4);memcpy(&tno,td.data()+pos+4,4);k=td[pos+8];z=td[pos+9];pos+=10;uint16_t ms[11]={};memcpy(ms,td.data()+pos,2*k);pos+=2*k;targ[packrow(ms,k)]={child,tno};}
 ifstream si("/tmp/internalstream/full_scanstream_internal.bin",ios::binary);vector<char> sb((istreambuf_iterator<char>(si)),{});size_t sp=4;const int N=1147086;vector<array<uint16_t,11>> rows(N);vector<uint8_t> dep(N);vector<uint32_t> par(N,0xffffffff);vector<uint16_t> dc(N);
 for(int z=0;z<N;z++){uint32_t cnt;memcpy(&cnt,sb.data()+sp+6,4);sp+=10;for(uint32_t q=0;q<cnt;q++){char*r=sb.data()+sp+24*q;uint8_t typ=r[6];if(typ==0){uint16_t ca;memcpy(&ca,r+4,2);uint32_t tg;memcpy(&tg,r+8,4);if(tg<N){par[tg]=z;dc[tg]=ca;dep[tg]=dep[z]+1;}}}sp+=24ull*cnt;}
 unordered_set<Key,KH> internal,term;internal.reserve(1200000);term.reserve(5000000);
 for(int i=1;i<N;i++)if(par[i]!=0xffffffff){int p=par[i],k=dep[p];copy_n(rows[p].begin(),k,rows[i].begin());rows[i][k]=dc[i];sort(rows[i].begin(),rows[i].begin()+k+1);}
 for(int i=1;i<N;i++)if(par[i]!=0xffffffff){int k=dep[i];auto key=packrow(rows[i].data(),k);if(targ.count(key))internal.insert(key);}
 ifstream ti("/tmp/internalstream/terminal_edges_internal.bin",ios::binary);ti.seekg(4);while(true){TE e;ti.read((char*)&e,sizeof(e));if(!ti)break;if(!e.dense)continue;int d=dep[e.p],k=d+1;array<uint16_t,11> ms{};copy_n(rows[e.p].begin(),d,ms.begin());ms[d]=e.cand;sort(ms.begin(),ms.begin()+k);auto key=packrow(ms.data(),k);if(targ.count(key))term.insert(key);}
 size_t both=0;for(auto&k:internal)if(term.count(k))both++;
 unordered_set<Key,KH> uni=internal;uni.insert(term.begin(),term.end());
 cout<<"UNIONMAP internal "<<internal.size()<<" terminal "<<term.size()<<" both "<<both<<" union "<<uni.size()<<" target "<<targ.size()<<" missing "<<(targ.size()-uni.size())<<"\n";
}
