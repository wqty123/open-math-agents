#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream f("/tmp/internalstream/full_scanstream_internal.bin",ios::binary);f.seekg(0,ios::end);size_t sz=f.tellg();f.seekg(0);vector<char>b(sz);f.read(b.data(),sz);size_t pos=4;int N=1147086;
 vector<int> par(N);vector<array<uint16_t,11>> rows(N);vector<int> dep(N);
 struct R{int z,cand,typ,target;uint64_t perm;};vector<R> rs;rs.reserve(2500000);
 vector<int> defp(N,-1),defc(N);
 for(int z=0;z<N;z++){
  uint32_t p;memcpy(&p,b.data()+pos,4);int c=(unsigned char)b[pos+5];uint32_t cnt;memcpy(&cnt,b.data()+pos+6,4);pos+=10;
  par[z]=p;dep[z]=(unsigned char)b[pos+4];
  for(unsigned j=0;j<cnt;j++){
   uint16_t cand;memcpy(&cand,b.data()+pos+4,2);int typ=(unsigned char)b[pos+6];uint32_t target;memcpy(&target,b.data()+pos+8,4);uint64_t perm;memcpy(&perm,b.data()+pos+16,8);
   if(typ<2)rs.push_back({z,cand,typ,(int)target,perm});
   if(typ==0){defp[target]=z;defc[target]=cand;}
   pos+=24;
  }
 }
 dep[0]=0;
 for(int i=1;i<N;i++){
  int p=defp[i];if(p<0){cerr<<"missing def "<<i<<"\n";return 2;}
  dep[i]=dep[p]+1;copy_n(rows[p].begin(),dep[p],rows[i].begin());rows[i][dep[p]]=defc[i];sort(rows[i].begin(),rows[i].begin()+dep[i]);
 }
 auto conv=[&](uint64_t p4){uint64_t w=0;for(int v=0;v<13;v++)w|=((p4>>(4*v))&15ull)<<(5*v);return w;};
 auto apply=[&](uint64_t w,int m){int out=0;for(int x=0;x<13;x++)if((m>>x)&1)out|=1<<((w>>(5*x))&31);return out;};
 size_t checked=0,bad=0,nonident=0;
 for(auto &r:rs){
  uint64_t w=conv(r.perm);array<uint16_t,11> got{};int k=dep[r.z]+1;
  for(int i=0;i<dep[r.z];i++)got[i]=apply(w,rows[r.z][i]);
  got[dep[r.z]]=apply(w,r.cand);sort(got.begin(),got.begin()+k);
  bool eq=true;for(int i=0;i<k;i++)if(got[i]!=rows[r.target][i])eq=false;
  checked++;if(!eq){bad++;if(bad<3)cerr<<"bad z"<<r.z<<" cand"<<r.cand<<" typ"<<r.typ<<" target"<<r.target<<"\n";}
  if(r.typ==0&&r.perm!=0xcba9876543210ull)nonident++;
 }
 cout<<"checked "<<checked<<" bad "<<bad<<" type0_nonident "<<nonident<<"\n";
 return bad?1:0;
}
