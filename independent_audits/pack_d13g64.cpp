#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream in("/tmp/target_rows.bin",ios::binary);vector<char> b((istreambuf_iterator<char>(in)),{});
 ifstream bin2("/tmp/d13g32_codes.bin",ios::binary);vector<unsigned char> dummy((istreambuf_iterator<char>(bin2)),{});
 map<uint32_t,int> sp={{10467,32},{60656,39},{10445,35},{10514,41},{10538,63},{10574,45},{10586,38},{10632,34},{22512,45},{25868,32},{25869,35},{39473,45},{60306,32},{63402,32},{154338,36},{263426,37},{285400,40},{311148,39},{316215,35},{323131,35},{3876270,62}};
 size_t pos=0,N=7157240;vector<unsigned char> codes;int fb=0;
 while(pos<b.size()){
  uint32_t gi,no;memcpy(&gi,b.data()+pos,4);memcpy(&no,b.data()+pos+4,4);uint8_t k=b[pos+8],code=b[pos+9];pos+=10+2*k;
  int c;
  if(sp.count(gi))c=sp[gi];
  else if(gi==62891){c=31;fb++;}
  else if(code<32)c=code;
  else {cerr<<"unmapped special "<<gi<<"\n";return 1;}
  codes.push_back(c);
 }
 if(codes.size()!=N){cerr<<"bad N\n";return 1;}
 vector<unsigned char> out((N*6+7)/8);
 for(size_t i=0;i<N;i++)for(int z=0;z<6;z++)if((codes[i]>>z)&1)out[(i*6+z)/8]|=1<<((i*6+z)%8);
 ofstream("/tmp/d13g64_target_codes6.bin",ios::binary).write((char*)out.data(),out.size());
 // fallback explicit colors for deterministic sorted block order of row 62891
 unsigned char cols[55]={11,10,12,9,6,8,11,6,9,7,12,4,7,3,1,1,6,4,0,2,1,8,4,5,11,5,2,3,8,8,12,0,2,5,10,10,7,5,1,3,0,5,4,8,10,0,1,12,3,2,1,0,12,7,4};
 ofstream fo("/tmp/d13g64_fallback.bin",ios::binary);uint32_t one=1,gi=62891,no=52939;uint8_t nb=55;
 fo.write((char*)&one,4);fo.write((char*)&gi,4);fo.write((char*)&no,4);fo.write((char*)&nb,1);fo.write((char*)cols,55);
 cerr<<"packed "<<N<<" bytes "<<out.size()<<" fallback "<<fb<<"\n";
}
