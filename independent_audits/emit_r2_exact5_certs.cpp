#include <bits/stdc++.h>
using namespace std;static const int NV=13,K=13;
static inline int pc(int x){return __builtin_popcount((unsigned)x);}
struct BigEnum{
 int d=0,adj[11]{},col[11]{};
 bool init(const vector<int>&ms){
  d=ms.size();for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(ms[i]&ms[j]){adj[i]|=1<<j;adj[j]|=1<<i;}
  for(int i=0;i<d;i++)col[i]=-1;
  return true;
 }
 function<bool(int,function<bool()>)> rec;
 bool each(int z,function<bool()> cb){
  if(z==d)return cb();
  int best=-1,bf=0,bs=-1;
  for(int i=0;i<d;i++)if(col[i]<0){int f=0;for(int j=0;j<d;j++)if((adj[i]>>j&1)&&col[j]>=0)f|=1<<col[j];int sc=pc(f);if(sc>bs){best=i;bf=f;bs=sc;}}
  for(int c=0;c<5;c++)if(!(bf>>c&1)){col[best]=c;if(each(z+1,cb))return true;}
  col[best]=-1;return false;
 }
};
bool colorableK(const vector<int>&ms,int K){
 int d=ms.size(),adj[11]={},col[11];for(int i=0;i<d;i++)col[i]=-1;
 for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(ms[i]&ms[j]){adj[i]|=1<<j;adj[j]|=1<<i;}
 function<bool(int)> bt=[&](int z){if(z==d)return true;int best=-1,bf=0,bs=-1;for(int i=0;i<d;i++)if(col[i]<0){int f=0;for(int j=0;j<d;j++)if((adj[i]>>j&1)&&col[j]>=0)f|=1<<col[j];int sc=pc(f);if(sc>bs){best=i;bf=f;bs=sc;}}for(int c=0;c<K;c++)if(!(bf>>c&1)){col[best]=c;if(bt(z+1))return true;}col[best]=-1;return false;};
 return bt(0);
}
bool solveFixed(const vector<int>&ms,const int bc[11],int outass[100]=nullptr,int cap=100000){
 bool covered[NV][NV]={};
 for(int A:ms){int vs[5],z=0;for(int x=0;x<NV;x++)if(A>>x&1)vs[z++]=x;for(int i=0;i<z;i++)for(int j=i+1;j<z;j++)covered[vs[i]][vs[j]]=covered[vs[j]][vs[i]]=1;}
 int eu[100],ev[100],ne=0;for(int u=0;u<NV;u++)for(int v=u+1;v<NV;v++)if(!covered[u][v]){eu[ne]=u;ev[ne]=v;ne++;}
 int unionc[K]={};for(int i=0;i<(int)ms.size();i++)unionc[bc[i]]|=ms[i];
 int base[100],inc[NV][100],inccnt[NV]={};
 for(int i=0;i<ne;i++){int f=0;for(int c=0;c<K;c++)if((unionc[c]>>eu[i]&1)||(unionc[c]>>ev[i]&1))f|=1<<c;base[i]=((1<<K)-1)&~f;inc[eu[i]][inccnt[eu[i]]++]=i;inc[ev[i]][inccnt[ev[i]]++]=i;}
 int used[NV]={},ass[100];for(int i=0;i<ne;i++)ass[i]=-1;int left=ne,nodes=0;
 function<bool()> bt=[&](){
  if(!left)return true;if(++nodes>cap)return false;
  int best=-1,bestav=0,bestn=99;
  for(int i=0;i<ne;i++)if(ass[i]<0){int av=base[i]&~(used[eu[i]]|used[ev[i]]);int n=pc(av);if(n<bestn){best=i;bestav=av;bestn=n;if(!n)break;}}
  if(!bestn)return false;int i=best,u=eu[i],v=ev[i],mm=bestav;
  while(mm){int bit=mm&-mm,c=__builtin_ctz(mm);mm&=mm-1;ass[i]=c;used[u]|=bit;used[v]|=bit;left--;bool ok=1;
   for(int wi=0;wi<2&&ok;wi++){int w=wi?v:u;for(int z=0;z<inccnt[w];z++){int j=inc[w][z];if(ass[j]<0&&!(base[j]&~(used[eu[j]]|used[ev[j]]))){ok=0;break;}}}
   if(ok&&bt())return true;left++;used[u]&=~bit;used[v]&=~bit;ass[i]=-1;if(nodes>cap)return false;}
  return false;
 };
 bool ok=bt(); if(ok&&outass)for(int i=0;i<ne;i++)outass[i]=ass[i]; return ok;
}
int main(){
 ofstream out("/home/ubuntu/r2_exact5_certificates.txt");
 long long scanned=0,exact5=0,solved=0;
 for(int d=8;d<=11;d++){
  ifstream in("/home/ubuntu/allrows_K5_d"+to_string(d)+".txt");string line;
  while(getline(in,line)){
   if(line.empty())continue;istringstream ss(line);int dd;string sh;ss>>dd>>sh;vector<int>ms(dd);for(int&x:ms)ss>>x;
   int sm=0;for(int A:ms)sm|=A;if(pc(sm)!=13)continue;
   int ex[13]={},rep[13]={};for(int A:ms){int z=pc(A);for(int x=0;x<13;x++)if(A>>x&1)ex[x]+=z-1,rep[x]++;}
   bool hr1=0,hr2=0;for(int x=0;x<13;x++){int p=12-ex[x];if(p>=8){if(rep[x]==1)hr1=1;else if(rep[x]==2)hr2=1;}}
   if(hr1||!hr2)continue;
   scanned++;
   if(!colorableK(ms,5)||colorableK(ms,4))continue;
   exact5++;
   BigEnum be;be.init(ms);bool good=false;int finalbc[11],edgeass[100];
   be.each(0,[&](){int ass[100];bool g=solveFixed(ms,be.col,ass);if(g){good=true;for(int i=0;i<dd;i++)finalbc[i]=be.col[i];for(int i=0;i<100;i++)edgeass[i]=ass[i];}return g;});
   if(!good)continue;
   solved++;
   out<<d;
   for(int A:ms)out<<' '<<A;
   out<<" |";
   for(int i=0;i<dd;i++)out<<' '<<finalbc[i];
   // output pair colors in Lean pairMasks order: j outer, i inner, only uncovered pairs
   bool covered[13][13]={};
   for(int A:ms){int vs[5],z=0;for(int x=0;x<13;x++)if(A>>x&1)vs[z++]=x;for(int ii=0;ii<z;ii++)for(int jj=ii+1;jj<z;jj++)covered[vs[ii]][vs[jj]]=covered[vs[jj]][vs[ii]]=1;}
   // reconstruct internal edge indexing u outer,v inner
   int eu[100],ev[100],ne=0;for(int u=0;u<13;u++)for(int v=u+1;v<13;v++)if(!covered[u][v]){eu[ne]=u;ev[ne]=v;ne++;}
   out<<" |";
   for(int j=0;j<13;j++)for(int i=0;i<j;i++)if(!covered[i][j]){
      int k=0;while(k<ne&&(eu[k]!=i||ev[k]!=j))k++;
      out<<' '<<edgeass[k];
   }
   out<<"\n";
  }
 }
 cerr<<"scanned "<<scanned<<" exact5 "<<exact5<<" emitted "<<solved<<"\n";
}
