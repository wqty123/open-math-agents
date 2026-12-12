#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
static inline int pc(int x){return __builtin_popcount((unsigned)x);}
int main(){
 int NS=7256376;
 ifstream ef("/tmp/sicm0001_edges.bin",ios::binary);vector<unsigned char>e((istreambuf_iterator<char>(ef)),{});size_t ne=e.size()/24;
 vector<uint32_t> par(NS,0),childdef(NS,0);vector<uint16_t> defcand(NS,0);vector<uint8_t> typarr;
 vector<vector<uint16_t>> out(NS);vector<int> edgecount(NS);
 for(size_t z=0;z<ne;z++){unsigned char*p=e.data()+z*24;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);uint16_t ca;memcpy(&ca,p+8,2);uint8_t typ=p[10];
  out[pid].push_back(ca);edgecount[pid]++;
  if(typ==0){par[cid]=pid;defcand[cid]=ca;}
 }
 // Build orbit-correct representatives by inserting the type0 candidate into parent rep.
 // Global permutation of any representative does not affect scan pass semantics/counts.
 vector<array<uint16_t,11>> rows(NS);vector<uint8_t> kk(NS,0);
 rows[0].fill(0);kk[0]=0;
 for(int cid=1;cid<NS;cid++){
  int p=par[cid];rows[cid].fill(0);kk[cid]=kk[p]+1;
  for(int i=0;i<kk[p];i++)rows[cid][i]=rows[p][i];
  rows[cid][kk[p]]=defcand[cid];
 }
 vector<uint16_t> all;for(int m=1;m<(1<<13);m++){int z=pc(m);if(z>=3&&z<=5)all.push_back(m);}
 vector<int> parentIds;for(int i=0;i<NS;i++)if(edgecount[i])parentIds.push_back(i);
 cerr<<"built reps edge parents "<<parentIds.size()<<" candidates "<<all.size()<<"\n";
 auto costrow=[](int m){int z=pc(m);return z==3?2:z==4?5:9;};
 long long stats[8]={0,0,0,0,0,0,0,0};
 #pragma omp parallel for schedule(dynamic,256) reduction(+:stats[:8])
 for(int pi=0;pi<(int)parentIds.size();pi++){
  int pid=parentIds[pi];int k=kk[pid];int basecost=0;for(int i=0;i<k;i++)basecost+=costrow(rows[pid][i]);
  vector<uint16_t> pass;
  for(uint16_t cm:all){
   int cs=pc(cm);bool sizeok=true;for(int i=0;i<k;i++)if(pc(rows[pid][i])>cs)sizeok=false;
   if(!sizeok)continue;
   int cost=basecost+costrow(cm);if(cost>23)continue;
   bool dup=false,lin=true;int icx=0;
   for(int i=0;i<k;i++){
    if(rows[pid][i]==cm)dup=true;
    int inter=pc(rows[pid][i]&cm);if(inter>1)lin=false;if(inter>0)icx++;
   }
   if(dup||!lin)continue;
   bool tied=true;
   for(int i=0;i<k;i++)if(pc(rows[pid][i])==cs){
    int icm=0;for(int j=0;j<k;j++)if(j!=i&&(rows[pid][j]&rows[pid][i]))icm++;
    int inter=(rows[pid][i]&cm)?1:0;
    if(icx < icm + inter)tied=false;
   }
   if(tied)pass.push_back(cm);
  }
  auto ov=out[pid];sort(ov.begin(),ov.end());
  int missing=0,extra=0;size_t a=0,b=0;
  while(a<pass.size()||b<ov.size()){
   if(b>=ov.size()||(a<pass.size()&&pass[a]<ov[b])){missing++;a++;}
   else if(a>=pass.size()||ov[b]<pass[a]){extra++;b++;}
   else{a++;b++;}
  }
  stats[0]+=pass.size();stats[1]+=ov.size();stats[2]+=missing;stats[3]+=extra;stats[4]+=(pass==ov);stats[5]+=(pass!=ov);
 }
 cerr<<"parents exact "<<stats[4]<<" mismatch "<<stats[5]<<" passSum "<<stats[0]<<" edgeSum "<<stats[1]<<" missing "<<stats[2]<<" extra "<<stats[3]<<"\n";
}
