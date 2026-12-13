#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream rf("/tmp/target_rows_sicm0001.bin",ios::binary);
 long long rows=0,totalcand=0;int maxcand=0;map<int,long long> hist,byk[12];
 double sums=0;
 while(1){uint32_t gi,ord;unsigned char k0,res;rf.read((char*)&gi,4);rf.read((char*)&ord,4);rf.read((char*)&k0,1);rf.read((char*)&res,1);if(!rf)break;int k=k0;uint16_t ms[11]={};rf.read((char*)ms,2*k);rows++;
  int pc[11],ic[11];int mx=0;
  for(int i=0;i<k;i++){pc[i]=__builtin_popcount(ms[i]);mx=max(mx,pc[i]);}
  int maxic=0;
  for(int i=0;i<k;i++){ic[i]=0;if(pc[i]==mx){for(int j=0;j<k;j++)if(i!=j&&(ms[i]&ms[j]))ic[i]++;maxic=max(maxic,ic[i]);}}
  int cand=0;for(int i=0;i<k;i++)if(pc[i]==mx&&ic[i]==maxic)cand++;
  hist[cand]++;byk[k][cand]++;totalcand+=cand;maxcand=max(maxcand,cand);sums+=k;
 }
 cerr<<"rows "<<rows<<" totalcand "<<totalcand<<" mean "<<(double)totalcand/rows<<" maxcand "<<maxcand<<" meanK "<<sums/rows<<"\n";
 for(auto&p:hist)cerr<<"cand "<<p.first<<" count "<<p.second<<"\n";
 cerr<<"byK\n";for(int k=6;k<=11;k++){cerr<<"K"<<k;for(auto&p:byk[k])cerr<<" "<<p.first<<":"<<p.second;cerr<<"\n";}
}
