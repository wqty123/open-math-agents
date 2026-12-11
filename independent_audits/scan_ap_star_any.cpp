#include <bits/stdc++.h>
using namespace std;
int modpow(int a,int e){int r=1;while(e){if(e&1)r=r*a%13;a=a*a%13;e/=2;}return r;}
int inv13(int a){return modpow((a%13+13)%13,11);}
struct Sol{int rank=0;bool inj=false;array<int,13> x{};};
Sol solveLoop(int masks[11],int code,int vv[11][3]){
 int A[11][13]={};int q=code;
 for(int i=0;i<11;i++){int d=q%3;q/=3;int z=vv[i][d],x=vv[i][(d+1)%3],y=vv[i][(d+2)%3];A[i][x]=1;A[i][y]=1;A[i][z]=11;}
 int B[11][13];memcpy(B,A,sizeof B);int rank=0,pivcol[11];
 for(int c=0;c<13&&rank<11;c++){
  int p=-1;for(int r=rank;r<11;r++)if(B[r][c]){p=r;break;}
  if(p<0)continue;
  if(p!=rank)for(int j=0;j<13;j++)swap(B[p][j],B[rank][j]);
  int iv=inv13(B[rank][c]);for(int j=0;j<13;j++)B[rank][j]=B[rank][j]*iv%13;
  for(int r=0;r<11;r++)if(r!=rank&&B[r][c]){int f=B[r][c];for(int j=0;j<13;j++)B[r][j]=(B[r][j]+13-f*B[rank][j]%13)%13;}
  pivcol[rank]=c;rank++;
 }
 Sol out;out.rank=rank;
 bool ispiv[13]={};for(int i=0;i<rank;i++)ispiv[pivcol[i]]=true;
 vector<int> freecols;for(int c=0;c<13;c++)if(!ispiv[c])freecols.push_back(c);
 int dim=freecols.size();if(dim>4)return out;
 vector<array<int,13>> basis;
 for(int fc:freecols){
  array<int,13> x{};x[fc]=1;
  for(int r=0;r<rank;r++)x[pivcol[r]]=(13-B[r][fc])%13;
  basis.push_back(x);
 }
 int total=1;for(int i=0;i<dim;i++)total*=13;
 for(int cd=1;cd<total;cd++){
  int co[4]={};q=cd;array<int,13> x{};
  for(int i=0;i<dim;i++){co[i]=q%13;q/=13;}
  for(int i=0;i<dim;i++)if(co[i])for(int v=0;v<13;v++)x[v]=(x[v]+co[i]*basis[i][v])%13;
  unsigned seen=0;bool all=true;
  for(int v=0;v<13;v++){unsigned bit=1u<<x[v];if(seen&bit){all=false;break;}seen|=bit;}
  if(all){out.inj=true;out.x=x;return out;}
 }
 return out;
}
bool listColorable(int masks[11],array<int,13> lab,vector<array<int,13>>& listsOut){
 int inv[13];for(int v=0;v<13;v++)inv[lab[v]]=v;
 int cov[13]={};
 for(int i=0;i<11;i++)for(int a=0;a<13;a++)if(masks[i]&(1<<a))for(int b=0;b<13;b++)if((masks[i]&(1<<b))&&a!=b)cov[a]|=1<<b;
 int vv[11][3];for(int i=0;i<11;i++){int k=0;for(int v=0;v<13;v++)if(masks[i]&(1<<v))vv[i][k++]=v;}
 vector<array<int,13>> lists(11);vector<int> lsz(11);
 for(int i=0;i<11;i++){
  int n=0;
  for(int c=0;c<13;c++){
   bool ok=true;
   for(int a=0;a<3;a++){
    int x=vv[i][a];int pv=inv[(c-lab[x]+26)%13];
    if(pv!=x&&!(cov[x]&(1<<pv))){ok=false;break;}
   }
   if(ok)lists[i][n++]=c;
  }
  lsz[i]=n;
  if(n==0)return false;
 }
 vector<array<int,13>> compact(11);for(int i=0;i<11;i++){for(int j=0;j<13;j++)compact[i][j]=lists[i][j];}
 int assign[11];fill(assign,assign+11,-1);
 function<bool(int)> bt=[&](int done){
  if(done==11)return true;
  int best=-1,bestn=99;int avail[11][13]={},an[11]={};
  for(int i=0;i<11;i++)if(assign[i]<0){
   int n=0;
   for(int t=0;t<lsz[i];t++){
    int c=lists[i][t];bool ok=true;
    for(int j=0;j<11;j++)if(assign[j]>=0&&(masks[i]&masks[j])&&assign[j]==c){ok=false;break;}
    if(ok)avail[i][n++]=c;
   }
   an[i]=n;if(n<bestn){bestn=n;best=i;}
  }
  int i=best;if(bestn==0)return false;
  for(int t=0;t<bestn;t++){
   assign[i]=avail[i][t];
   if(bt(done+1))return true;
   assign[i]=-1;
  }
  return false;
 };
 bool ok=bt(0);
 if(ok)listsOut=lists;
 return ok;
}
int main(){
 vector<string> lines;ifstream fin("/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt");string line;
 while(getline(fin,line)){istringstream ss(line);int d;string sup;ss>>d>>sup;if(sup=="1fff")lines.push_back(line);}
 mt19937 rng(123456);vector<int> rowids;while((int)rowids.size()<100){int rr=rng()%lines.size();if(find(rowids.begin(),rowids.end(),rr)==rowids.end())rowids.push_back(rr);}
 int anyInj=0,anyColor=0,noPure=0;
 for(int z:rowids){
  istringstream ss(lines[z]);int d;string sup;ss>>d>>sup;int masks[11];for(int i=0;i<11;i++)ss>>masks[i];
  int vv[11][3];for(int i=0;i<11;i++){int k=0;for(int v=0;v<13;v++)if(masks[i]&(1<<v))vv[i][k++]=v;}
  int deg[13]={};
  for(int i=0;i<11;i++)for(int k=0;k<3;k++)deg[vv[i][k]]++;
  bool hi=false,hc=false;int injcodes=0,colorcodes=0,firstcode=-1;
  for(int center=0;center<13;center++){
   int dig[11];vector<int> freeblocks;
   for(int i=0;i<11;i++){
    int pos=-1;for(int k=0;k<3;k++)if(vv[i][k]==center)pos=k;
    if(pos>=0)dig[i]=pos;else{dig[i]=-1;freeblocks.push_back(i);}
   }
   int nf=freeblocks.size(),total=1;
   for(int i=0;i<nf;i++)total*=3;
   for(int sub=0;sub<total;sub++){
    int q=sub;for(int idx=0;idx<nf;idx++){dig[freeblocks[idx]]=q%3;q/=3;}
    int code=0,place=1;
    for(int i=0;i<11;i++){code+=dig[i]*place;place*=3;}
    Sol s=solveLoop(masks,code,vv);if(!s.inj)continue;hi=true;injcodes++;
    vector<array<int,13>> ll;
    if(listColorable(masks,s.x,ll)){hc=true;colorcodes++;if(firstcode<0)firstcode=code;}
   }
  }
  anyInj+=hi;anyColor+=hc;noPure+=!hi;
  cout<<"{\"row\":"<<z<<",\"inj\":"<<hi<<",\"injcodes\":"<<injcodes<<",\"colorable\":"<<hc<<",\"colorcodes\":"<<colorcodes<<",\"firstcolorcode\":"<<firstcode<<"}\n";
 }
 cerr<<"starAnyCenter anyInj "<<anyInj<<"/100 anyColor "<<anyColor<<"/100 noPure "<<noPure<<"\n";
}
