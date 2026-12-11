#include <bits/stdc++.h>
using namespace std;
int modpow(int a,int e){int r=1;while(e){if(e&1)r=r*a%13;a=a*a%13;e/=2;}return r;}
int inv13(int a){return modpow((a%13+13)%13,11);}
struct LinSol{int rank=0;bool inj=false;array<int,13> x{};int dim=0;};
LinSol solveSys(int A[11][13],bool enumerateDim){
 int B[11][13];memcpy(B,A,sizeof B);int rank=0;int pivcol[11];
 for(int c=0;c<13&&rank<11;c++){
  int p=-1;for(int r=rank;r<11;r++)if(B[r][c]){p=r;break;}
  if(p<0)continue;
  if(p!=rank)for(int j=0;j<13;j++)swap(B[p][j],B[rank][j]);
  int iv=inv13(B[rank][c]);for(int j=0;j<13;j++)B[rank][j]=B[rank][j]*iv%13;
  for(int r=0;r<11;r++)if(r!=rank&&B[r][c]){
   int f=B[r][c];for(int j=0;j<13;j++)B[r][j]=(B[r][j]+13-f*B[rank][j]%13)%13;
  }
  pivcol[rank]=c;rank++;
 }
 LinSol out;out.rank=rank;
 bool ispiv[13]={};for(int i=0;i<rank;i++)ispiv[pivcol[i]]=true;
 vector<int> freecols;for(int c=0;c<13;c++)if(!ispiv[c])freecols.push_back(c);
 int dim=freecols.size();out.dim=dim;
 if((!enumerateDim && dim!=2) || dim>4)return out;
 vector<array<int,13>> basis;
 for(int fi=0;fi<dim;fi++){
  array<int,13> x{};x[freecols[fi]]=1;
  for(int r=0;r<rank;r++)x[pivcol[r]]=(13-B[r][freecols[fi]])%13;
  basis.push_back(x);
 }
 if(!enumerateDim){
  // nullity two: one direction constant, so check basis vectors only
  for(auto &x:basis)if(set<int>(x.begin(),x.end()).size()==13){out.inj=true;out.x=x;return out;}
  return out;
 }
 int total=1;for(int i=0;i<dim;i++)total*=13;
 for(int code=1;code<total;code++){
  int q=code,co[4]={};array<int,13> x{};
  for(int i=0;i<dim;i++){co[i]=q%13;q/=13;}
  for(int i=0;i<dim;i++)for(int v=0;v<13;v++)x[v]=(x[v]+co[i]*basis[i][v])%13;
  if(set<int>(x.begin(),x.end()).size()==13){out.inj=true;out.x=x;return out;}
 }
 return out;
}
struct Hit{int row,code,crossblock,w,conf;array<int,13> lab;vector<int> colors;};
int main(){
 vector<string> lines;ifstream fin("/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt");string line;
 while(getline(fin,line)){istringstream ss(line);int d;string sup;ss>>d>>sup;if(sup=="1fff")lines.push_back(line);}
 for(int z=0;z<5;z++){
  istringstream ss(lines[z]);int d;string sup;ss>>d>>sup;int masks[11];for(int i=0;i<11;i++)ss>>masks[i];
  int vv[11][3];for(int i=0;i<11;i++){int k=0;for(int v=0;v<13;v++)if(masks[i]&(1<<v))vv[i][k++]=v;}
  bool cov[13][13]={};
  for(int i=0;i<11;i++)for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)cov[vv[i][a]][vv[i][b]]=cov[vv[i][b]][vv[i][a]]=true;
  bool found=false;int foundcode=-1,foundcb=-1,foundw=-1,foundconf=-1,rankout=-1;
  int basecount=0;
  for(int code=0;code<177147 && !found;code++){
   int A0[11][13]={};int q=code;int apex[11],xx[11],yy[11];
   for(int i=0;i<11;i++){
    int d0=q%3;q/=3;int z0=vv[i][d0],x=vv[i][(d0+1)%3],y=vv[i][(d0+2)%3];
    apex[i]=z0;xx[i]=x;yy[i]=y;
    A0[i][x]=1;A0[i][y]=1;A0[i][z0]=11;
   }
   LinSol base=solveSys(A0,false);
   if(!base.inj)continue;
   int conf=0;
   for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)if((masks[i]&masks[j])&&apex[i]==apex[j])conf++;
   if(conf>2)continue;
   basecount++;
   for(int cb1=0;cb1<11 && !found;cb1++)for(int cb2=cb1+1;cb2<11 && !found;cb2++){
    int z1=apex[cb1],z2=apex[cb2];
    vector<int> ns1,ns2;
    for(int w=0;w<13;w++){
     if(w!=z1&&w!=xx[cb1]&&w!=yy[cb1]&&cov[z1][w])ns1.push_back(w);
     if(w!=z2&&w!=xx[cb2]&&w!=yy[cb2]&&cov[z2][w])ns2.push_back(w);
    }
    for(int w1:ns1)for(int w2:ns2){
     int A[11][13];memcpy(A,A0,sizeof A);
     A[cb1][z1]=12;A[cb1][w1]=12;
     A[cb2][z2]=12;A[cb2][w2]=12;
     LinSol cs=solveSys(A,true);if(!cs.inj)continue;
     vector<int> colors(11);
     for(int i=0;i<11;i++)colors[i]=(cs.x[xx[i]]+cs.x[yy[i]])%13;
     bool proper=true;
     for(int i=0;i<11&&proper;i++)for(int j=i+1;j<11;j++)if((masks[i]&masks[j])&&colors[i]==colors[j]){proper=false;break;}
     if(proper){found=true;foundcode=code;foundcb=cb1*100+cb2;foundw=w1*100+w2;foundconf=conf;rankout=cs.rank;break;}
    }
   }
  }
  cout<<z<<(found?" HIT":" MISS")<<" basecount "<<basecount<<" code "<<foundcode<<" cb "<<foundcb<<" w "<<foundw<<" conf "<<foundconf<<" rank "<<rankout<<"\n";
 }
}
