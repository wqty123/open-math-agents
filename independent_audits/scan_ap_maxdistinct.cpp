#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
int modpow(int a,int e){int r=1;while(e){if(e&1)r=r*a%13;a=a*a%13;e/=2;}return r;}
int inv13(int a){return modpow((a%13+13)%13,11);}
struct Best{int val=-1;int code=-1;int rank=0;array<int,13>x{};};
Best scanrow(vector<int> masks){
 int vv[11][3];for(int i=0;i<11;i++){int k=0;for(int v=0;v<13;v++)if(masks[i]&(1<<v))vv[i][k++]=v;}
 Best best;
 #pragma omp parallel for schedule(dynamic,256)
 for(int code=0;code<177147;code++){
  int A[11][13]={};int q=code;
  for(int i=0;i<11;i++){int d=q%3;q/=3;int z=vv[i][d],x=vv[i][(d+1)%3],y=vv[i][(d+2)%3];A[i][x]=1;A[i][y]=1;A[i][z]=11;}
  int rank=0,pivcol[11];
  for(int c=0;c<13&&rank<11;c++){
   int p=-1;for(int r=rank;r<11;r++)if(A[r][c]){p=r;break;} if(p<0)continue;
   if(p!=rank)for(int j=0;j<13;j++)swap(A[p][j],A[rank][j]);
   int iv=inv13(A[rank][c]);for(int j=0;j<13;j++)A[rank][j]=A[rank][j]*iv%13;
   for(int r=0;r<11;r++)if(r!=rank&&A[r][c]){int f=A[r][c];for(int j=0;j<13;j++)A[r][j]=(A[r][j]+13-f*A[rank][j]%13)%13;}
   pivcol[rank]=c;rank++;
  }
  bool ispiv[13]={};for(int i=0;i<rank;i++)ispiv[pivcol[i]]=true;
  vector<int> freecols;for(int c=0;c<13;c++)if(!ispiv[c])freecols.push_back(c);
  int dim=freecols.size();if(dim>4)continue;
  vector<array<int,13>> basis;
  for(int fc:freecols){array<int,13>x{};x[fc]=1;for(int r=0;r<rank;r++)x[pivcol[r]]=(13-A[r][fc])%13;basis.push_back(x);}
  int total=1;for(int i=0;i<dim;i++)total*=13;
  for(int cd=1;cd<total;cd++){
   q=cd;array<int,13>x{};int co[4]={};for(int i=0;i<dim;i++){co[i]=q%13;q/=13;}
   for(int i=0;i<dim;i++)if(co[i])for(int v=0;v<13;v++)x[v]=(x[v]+co[i]*basis[i][v])%13;
   bool seen[13]={};int cnt=0;for(int v=0;v<13;v++)if(!seen[x[v]]){seen[x[v]]=true;cnt++;}
   #pragma omp critical
   if(cnt>best.val){best.val=cnt;best.code=code;best.rank=rank;best.x=x;}
  }
 }
 return best;
}
int main(){
 vector<vector<int>> rows={{7,25,98,392,1568,2177,2320,577,5121,4132,2088},{7,25,98,392,1568,2177,2320,577,5121,4132,4610},{7,25,98,140,800,1344,2177,5152,2568,4240,2068}};
 for(int ri=0;ri<3;ri++){
  Best b=scanrow(rows[ri]);
  cout<<"row "<<ri<<" maxdistinct "<<b.val<<" code "<<b.code<<" rank "<<b.rank<<" x";for(int v=0;v<13;v++)cout<<" "<<b.x[v];cout<<"\n";
  map<int,vector<int>> pos;for(int v=0;v<13;v++)pos[b.x[v]].push_back(v);
  cout<<" collisions";for(auto &[c,vs]:pos)if(vs.size()>1){cout<<" "<<c<<":";for(int v:vs)cout<<v<<",";}cout<<"\n";
 }
}
