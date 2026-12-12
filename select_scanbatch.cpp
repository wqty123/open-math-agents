#include <bits/stdc++.h>
using namespace std;inline int pc(int x){return __builtin_popcount((unsigned)x);}int szcost(int s){return s==3?2:s==4?5:s==5?9:99;}
int main(){
 ifstream in("/tmp/ss01_internal_rows.bin",ios::binary);vector<pair<int,array<uint16_t,11>>> pool;int N=7256376;array<int,12> cntk{},cntpure{};long long costdist[24]={};
 for(int z=0;z<N;z++){unsigned char hdr[23];in.read((char*)hdr,23);int k=hdr[0];uint16_t*a=(uint16_t*)(hdr+1);array<uint16_t,11> r{};copy(a,a+11,r.begin());cntk[k]++;int cost=0;bool pure=k>0;for(int i=0;i<k;i++){int s=pc(r[i]);cost+=szcost(s);if(s!=3)pure=false;}if(pure)cntpure[k]++;if(cost<24)costdist[cost]++;
  if(k==9&&pure&&cost==18)pool.push_back({z,r});}
 cerr<<"cntk";for(int i=0;i<12;i++)cerr<<" "<<i<<":"<<cntk[i];cerr<<"\npure";for(int i=0;i<12;i++)cerr<<" "<<i<<":"<<cntpure[i];cerr<<"\npool "<<pool.size()<<"\n";
 int cand=145,legal=0,acc=0,rej=0,ill=0;
 for(auto &[id,r]:pool){bool bad=false;for(int i=0;i<9;i++)if(pc(cand&r[i])>1)bad=true;bool le=!bad;int ic[9]={},inter[9]={};for(int i=0;i<9;i++)for(int j=0;j<9;j++)if(i!=j&&(r[i]&r[j]))ic[i]++;
  for(int i=0;i<9;i++)inter[i]=(r[i]&cand)!=0;int cc=accumulate(inter,inter+9,0),mb=*max_element(ic,ic+9);bool hit=false;for(int i=0;i<9;i++)if(inter[i]&&ic[i]==mb)hit=true;bool pass=(cc>mb)||(cc==mb&&!hit);if(!le)ill++;else if(pass)acc++;else rej++;}
 cerr<<"cand145 legal "<<legal<<" ill "<<ill<<" acc "<<acc<<" rej "<<rej<<" note legal formula omitted cost\n";
 ofstream o("/tmp/scanbatch_k9pure_c145.bin",ios::binary);o.write("SBK9C145",8);uint32_t n=min<size_t>(4096,pool.size());o.write((char*)&n,4);uint32_t zpad=0;o.write((char*)&zpad,4);for(int q=0;q<n;q++){uint32_t id=pool[q].first;o.write((char*)&id,4);auto &r=pool[q].second;o.write((char*)r.data(),22);o.write("\0\0",2);}cerr<<"wrote "<<n<<"\n";
}
