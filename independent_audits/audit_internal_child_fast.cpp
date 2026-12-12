#include <bits/stdc++.h>
using namespace std;using u8=uint8_t;using u16=uint16_t;using u32=uint32_t;using u64=unsigned long long;
int costof(int k){return k==3?2:k==4?5:9;}
struct E{u32 p,c;u16 ca;u8 ty;u64 pm;};
int main(){
 FILE*f=fopen("/tmp/e19scanprod/sicm0001_edges_v1.bin","rb");if(!f)return 2;fseek(f,96,SEEK_SET);vector<E> es(12664768);for(auto&e:es){u8 r[24];fread(r,1,24,f);memcpy(&e.p,r,4);memcpy(&e.c,r+4,4);memcpy(&e.ca,r+8,2);e.ty=r[10];memcpy(&e.pm,r+16,8);}fclose(f);
 vector<vector<u16>> rows(7256376);vector<int> pcost(7256376);
 for(auto&e:es)if(e.ty==0){rows[e.c]=rows[e.p];rows[e.c].push_back(e.ca);sort(rows[e.c].begin(),rows[e.c].end());pcost[e.c]=pcost[e.p]+costof(__builtin_popcount(e.ca));}
 vector<int> internalCount(7256376),positiveCount(7256376);
 for(auto&e:es){int cc=costof(__builtin_popcount(e.ca));if(pcost[e.p]+cc<=21)internalCount[e.p]++;positiveCount[e.p]++;}
 u64 z=0,nz=0,pos=0,nonpos=0,internal=0;
 for(auto&e:es){int cc=costof(__builtin_popcount(e.ca));if(pcost[e.p]+cc<=21){internal++;if(internalCount[e.c])nz++;else z++;if(positiveCount[e.c])pos++;else nonpos++;}}
 cerr<<"internal "<<internal<<" childNonzeroInternal "<<nz<<" childZeroInternal "<<z<<" childPositive "<<pos<<" childNonpositive "<<nonpos<<"\n";
 u32 badrows=0;for(u32 i=0;i<7256376;i++)if(rows[i]!=vector<u16>(rows[i]))badrows++;
}
