#include <bits/stdc++.h>
using namespace std;
static double nowt(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}

bool solveRow(int masks[11],uint64_t &rng,int outx[13],int outc[11],int maxtries=1000){
 int vv[11][3];
 for(int i=0;i<11;i++){int k=0;for(int v=0;v<13;v++)if(masks[i]>>v&1)vv[i][k++]=v;}
 int cov[13]={};
 for(int i=0;i<11;i++)for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)cov[vv[i][a]]|=1<<vv[i][b];
 int adj[11]={};
 for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)if(masks[i]&masks[j]){adj[i]|=1<<j;adj[j]|=1<<i;}
 for(int t=1;t<=maxtries;t++){
  int x[13];for(int i=0;i<13;i++)x[i]=i;
  for(int i=12;i>0;i--){rng=rng*6364136223846793005ULL+1442695040888963407ULL;int j=(rng>>33)%(i+1);swap(x[i],x[j]);}
  int inv[13];for(int i=0;i<13;i++)inv[x[i]]=i;
  int lists[11];bool nonzero=true;
  for(int i=0;i<11;i++){
   int lm=0;
   for(int c=0;c<13;c++){
    bool ok=true;
    for(int z=0;z<3;z++){
     int v=vv[i][z];int pv=inv[(c-x[v]+26)%13];
     if(pv!=v&&!(cov[v]&(1<<pv))){ok=false;break;}
    }
    if(ok)lm|=1<<c;
   }
   lists[i]=lm;if(!lm)nonzero=false;
  }
  if(!nonzero)continue;
  int assign[11];fill(assign,assign+11,-1);
  function<bool(int)> bt=[&](int done){
   if(done==11)return true;
   int best=-1,bestmask=0,bestn=99;
   for(int i=0;i<11;i++)if(assign[i]<0){
    int forbidden=0;
    for(int j=0;j<11;j++)if(assign[j]>=0&&(adj[i]&(1<<j)))forbidden|=1<<assign[j];
    int av=lists[i]&~forbidden;
    int n=__builtin_popcount((unsigned)av);
    if(n<bestn){bestn=n;best=i;bestmask=av;}
   }
   if(bestn==0)return false;
   int i=best;
   for(int c=0;c<13;c++)if(bestmask&(1<<c)){
    assign[i]=c;
    if(bt(done+1))return true;
   }
   assign[i]=-1;
   return false;
  };
  if(bt(0)){memcpy(outx,x,sizeof(x));memcpy(outc,assign,sizeof(assign));return true;}
 }
 return false;
}
int main(){
 ifstream fin("/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt");
 ofstream bout("/tmp/random_label_terminal_certs.bin",ios::binary);
 string line;uint64_t rng=88172645463325252ULL;
 long long rows=0,hit=0,miss=0;double st=nowt();
 vector<pair<long long,string>> misses;
 while(getline(fin,line)){
  istringstream ss(line);int d;string sup;ss>>d>>sup;if(sup!="1fff")continue;
  int masks[11];for(int i=0;i<11;i++)ss>>masks[i];
  int x[13],col[11];
  bool ok=solveRow(masks,rng,x,col);
  rows++;hit+=ok;miss+=!ok;
  if(!ok){misses.push_back({rows-1,line});static unsigned char zeros[12]={0};bout.write((char*)zeros,12);continue;}
  unsigned char buf[12];
  for(int i=0;i<12;i++){
   int a=(i<13?x[2*i]:0),b=0;
   // pack labels in first 6.5 bytes and colors in final 5.5 bytes consecutively: 24 nibbles total
  }
  unsigned char vals[24];
  for(int i=0;i<13;i++)vals[i]=x[i];
  for(int i=0;i<11;i++)vals[13+i]=col[i];
  for(int i=0;i<12;i++)buf[i]=(vals[2*i]<<4)|vals[2*i+1];
  bout.write((char*)buf,12);
 }
 bout.close();
 cerr<<"rows "<<rows<<" hit "<<hit<<" miss "<<miss<<" time "<<nowt()-st<<" filebytes "<<rows*12<<"\n";
 for(auto &z:misses)cerr<<"MISS "<<z.first<<" "<<z.second<<"\n";
}
