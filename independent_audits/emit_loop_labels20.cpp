#include <bits/stdc++.h>
using namespace std;
int modpow(int a,int e){int r=1;while(e){if(e&1)r=r*a%13;a=a*a%13;e/=2;}return r;}
int inv13(int a){return modpow((a%13+13)%13,11);}
struct Sol{int rank=0;bool inj=false;array<int,13> x{};};
Sol solveLoop(int masks[11],int code){
 int vv[11][3];for(int i=0;i<11;i++){int k=0;for(int v=0;v<13;v++)if(masks[i]&(1<<v))vv[i][k++]=v;}
 int A[11][13]={};int q=code;
 for(int i=0;i<11;i++){
  int d=q%3;q/=3;int z=vv[i][d],x=vv[i][(d+1)%3],y=vv[i][(d+2)%3];
  A[i][x]=1;A[i][y]=1;A[i][z]=11;
 }
 int B[11][13];memcpy(B,A,sizeof B);int rank=0,pivcol[11];
 for(int c=0;c<13&&rank<11;c++){
  int p=-1;for(int r=rank;r<11;r++)if(B[r][c]){p=r;break;}
  if(p<0)continue;
  if(p!=rank)for(int j=0;j<13;j++)swap(B[p][j],B[rank][j]);
  int iv=inv13(B[rank][c]);for(int j=0;j<13;j++)B[rank][j]=B[rank][j]*iv%13;
  for(int r=0;r<11;r++)if(r!=rank&&B[r][c]){int f=B[r][c];for(int j=0;j<13;j++)B[r][j]=(B[r][j]+13-f*B[rank][j]%13)%13;}
  pivcol[rank]=c;rank++;
 }
 Sol out;out.rank=rank;if(rank!=11)return out;
 bool ispiv[13]={};for(int i=0;i<rank;i++)ispiv[pivcol[i]]=true;
 vector<int> freecols;for(int c=0;c<13;c++)if(!ispiv[c])freecols.push_back(c);
 for(int fc:freecols){
  array<int,13> x{};x[fc]=1;
  for(int r=0;r<rank;r++)x[pivcol[r]]=(13-B[r][fc])%13;
  if(set<int>(x.begin(),x.end()).size()==13){out.inj=true;out.x=x;return out;}
 }
 return out;
}
int main(){
 vector<string> lines;ifstream fin("/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt");string line;
 while(getline(fin,line)){istringstream ss(line);int d;string sup;ss>>d>>sup;if(sup=="1fff")lines.push_back(line);}
 for(int z=0;z<20;z++){
  istringstream ss(lines[z]);int d;string sup;ss>>d>>sup;int masks[11];for(int i=0;i<11;i++)ss>>masks[i];
  int emitted=0;
  for(int code=0;code<177147&&emitted<20;code++){
   Sol s=solveLoop(masks,code);
   if(s.inj){
    cout<<"{\"row\":"<<z<<",\"code\":"<<code<<",\"label\":[";
    for(int v=0;v<13;v++){if(v)cout<<",";cout<<s.x[v];}
    cout<<"]}\n";emitted++;
   }
  }
  if(!emitted)cout<<"{\"row\":"<<z<<",\"code\":-1}\n";
 }
}
