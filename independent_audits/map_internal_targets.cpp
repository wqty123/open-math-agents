#include <bits/stdc++.h>
using namespace std;using Key=array<unsigned long long,3>;struct KH{size_t operator()(Key const&k)const noexcept{return (size_t)(k[0]^(k[0]>>29)^((k[1]<<7)|(k[1]>>57))^((k[2]<<21)|(k[2]>>43)));}};
static Key packrow(const uint16_t*ms,int k){Key out{0,0,0};for(int i=0;i<11;i++){unsigned long long v=i<k?ms[i]:0;int pos=i*13,word=pos/64,off=pos%64;out[word]|=v<<off;if(off+13>64)out[word+1]|=v>>(64-off);}out[2]^=(unsigned long long)k<<62;return out;}
static int supp(const array<uint16_t,11>&ms,int k){int u=0;for(int i=0;i<k;i++)u|=ms[i];return __builtin_popcount((unsigned)u);}
int main(){
 ifstream tf("/tmp/target_rows_sicm0001.bin",ios::binary);tf.seekg(0,ios::end);size_t fs=tf.tellg();tf.seekg(0);vector<char> td(fs);tf.read(td.data(),fs);unordered_map<Key,array<uint32_t,2>,KH> targ;targ.reserve(8000000);size_t pos=0;uint32_t recs=0;
 while(pos<fs){uint32_t child,tno;uint8_t k,z;memcpy(&child,td.data()+pos,4);memcpy(&tno,td.data()+pos+4,4);k=td[pos+8];z=td[pos+9];pos+=10;uint16_t ms[11]={};memcpy(ms,td.data()+pos,2*k);pos+=2*k;targ[packrow(ms,k)]={child,tno};recs++;}
 ifstream si("/tmp/internalstream/full_scanstream_internal.bin",ios::binary);vector<char> sb((istreambuf_iterator<char>(si)),{});size_t sp=4;const int N=1147086;vector<array<uint16_t,11>> rows(N);vector<uint8_t> dep(N);vector<uint32_t> par(N,0xffffffff);vector<uint16_t> dc(N);
 for(int z=0;z<N;z++){uint32_t cnt;memcpy(&cnt,sb.data()+sp+6,4);sp+=10;for(uint32_t q=0;q<cnt;q++){char*r=sb.data()+sp+24*q;uint8_t typ=r[6];if(typ==0){uint16_t ca;memcpy(&ca,r+4,2);uint32_t tg;memcpy(&tg,r+8,4);if(tg<N){par[tg]=z;dc[tg]=ca;dep[tg]=dep[z]+1;}}}sp+=24ull*cnt;}
 unordered_set<Key,KH> found;found.reserve(8000000);uint64_t internalMatch=0,eligible=0;array<uint64_t,12> dm{},de{};
 for(int i=1;i<N;i++)if(par[i]!=0xffffffff){int p=par[i],k=dep[p];copy_n(rows[p].begin(),k,rows[i].begin());rows[i][k]=dc[i];sort(rows[i].begin(),rows[i].begin()+k+1);}
 for(int i=1;i<N;i++)if(par[i]!=0xffffffff){int k=dep[i];int sp2=supp(rows[i],k);if(k>=6&&sp2>=12){eligible++;if(k<12)de[k]++;auto key=packrow(rows[i].data(),k);if(targ.count(key)){found.insert(key);internalMatch++;if(k<12)dm[k]++;}}}
 cerr<<"internal eligible "<<eligible<<" exact target instances "<<internalMatch<<" unique target covered "<<found.size()<<" target total "<<targ.size()<<"\n";
 cerr<<"depth eligible";for(int i=0;i<12;i++)if(de[i])cerr<<" k"<<i<<":"<<de[i];cerr<<"\ndepth match";for(int i=0;i<12;i++)if(dm[i])cerr<<" k"<<i<<":"<<dm[i];cerr<<"\n";
 cout<<"INTERNALMAP covered "<<found.size()<<" target "<<targ.size()<<" missing "<<(targ.size()-found.size())<<" eligible "<<eligible<<" instances "<<internalMatch<<"\n";
}
