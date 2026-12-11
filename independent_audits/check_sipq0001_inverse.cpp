#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream pin("/tmp/sipq0001_parentplanes.bin",ios::binary);vector<char> p((istreambuf_iterator<char>(pin)),{});
 ifstream rin("/tmp/sipp0001_rows.bin",ios::binary);vector<char> r((istreambuf_iterator<char>(rin)),{});
 if(p.size()<88||memcmp(p.data(),"SIPQ0001",8)||r.size()<64||memcmp(r.data(),"SIPP0001",8)){cerr<<"bad magic\n";return 1;}
 uint32_t R,G,W,B,C;memcpy(&R,p.data()+8,4);memcpy(&G,p.data()+12,4);memcpy(&W,p.data()+16,4);memcpy(&B,p.data()+20,4);memcpy(&C,p.data()+24,4);
 if(B!=237||p.size()!=88ull+C*B*512){cerr<<"bad plane shape\n";return 1;}
 ifstream gin("/tmp/sipp0001_groups.csv");string line;getline(gin,line);
 vector<array<int,4>> gs;while(getline(gin,line)){if(line.empty())continue;stringstream ss(line);string z;array<int,4> a;getline(ss,z,',');a[0]=stoi(z);getline(ss,z,',');a[1]=stoi(z);getline(ss,z,',');a[2]=stoi(z);getline(ss,z,',');a[3]=stoi(z);gs.push_back(a);}
 if(gs.size()!=G){cerr<<"group count mismatch\n";return 1;}
 auto bit=[&](uint32_t planebase,int z,int q)->int{
  size_t off=88ull+(planebase+z)*512+(q/8);return (p[off]>>(q%8))&1;
 };
 uint32_t chunkbase=0;long long errs=0,checked=0;
 for(auto a:gs){
  int lev=a[0],sz=a[1],st=a[2],n=a[3];int wc=(n+4095)/4096;
  for(int c=0;c<wc;c++){
   int lanes=min(4096,n-4096*c);
   for(int q0=0;q0<lanes;q0++){
    int rowi=st+c*4096+q0;const char*rr=r.data()+64+48ull*rowi;
    auto val=[&](int z0,int nb){int v=0;for(int z=0;z<nb;z++)v|=bit((chunkbase+c)*237,z0+z,q0)<<z;return v;};
    uint32_t state;memcpy(&state,rr,4);
    if((int)state!=val(0,23))errs++;
    if((int)(uint8_t)rr[4]!=val(23,5))errs++;
    if((int)(uint8_t)rr[5]!=val(28,3))errs++;
    for(int i=0;i<11;i++){
     uint16_t m;memcpy(&m,rr+8+2*i,2);
     if((int)m!=val(31+13*i,13))errs++;
     if((int)(uint8_t)rr[30+i]!=val(174+4*i,4))errs++;
    }
    if((int)(uint8_t)rr[41]!=val(218,4))errs++;
    uint16_t ism,tied;memcpy(&ism,rr+42,2);memcpy(&tied,rr+44,2);
    if((int)ism!=val(222,11))errs++;
    if((int)tied!=val(233,4))errs++;
    checked++;
   }
  }
  chunkbase+=wc;
 }
 cout<<"checked "<<checked<<" errors "<<errs<<"\n";
 return errs?1:0;
}
