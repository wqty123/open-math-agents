#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;

int modpow(int a,int e){int r=1;while(e){if(e&1)r=r*a%13;a=a*a%13;e/=2;}return r;}
int inv13(int a){return modpow((a%13+13)%13,11);}
struct LinSol{int rank=0;bool inj=false;array<int,13> x{};int dim=0;bool skipped=false;};
LinSol solveSys(const int A0[11][13]){
 int A[11][13];memcpy(A,A0,sizeof A);int rank=0;int pivcol[11];
 for(int c=0;c<13&&rank<11;c++){
  int p=-1;for(int r=rank;r<11;r++)if(A[r][c]){p=r;break;}
  if(p<0)continue;
  if(p!=rank)for(int j=0;j<13;j++)swap(A[p][j],A[rank][j]);
  int iv=inv13(A[rank][c]);for(int j=0;j<13;j++)A[rank][j]=A[rank][j]*iv%13;
  for(int r=0;r<11;r++)if(r!=rank&&A[r][c]){
   int f=A[r][c];for(int j=0;j<13;j++)A[r][j]=(A[r][j]+13-f*A[rank][j]%13)%13;
  }
  pivcol[rank]=c;rank++;
 }
 LinSol out;out.rank=rank;
 bool ispiv[13]={};for(int i=0;i<rank;i++)ispiv[pivcol[i]]=true;
 vector<int> freecols;for(int c=0;c<13;c++)if(!ispiv[c])freecols.push_back(c);
 int dim=freecols.size();out.dim=dim;
 long long total=1;for(int i=0;i<dim;i++)total*=13;
 if(total>5000000){out.skipped=true;return out;}
 vector<array<int,13>> basis;
 for(int fi=0;fi<dim;fi++){
  array<int,13> x{};x[freecols[fi]]=1;
  for(int r=0;r<rank;r++)x[pivcol[r]]=(13-A[r][freecols[fi]])%13;
  basis.push_back(x);
 }
 for(long long code=1;code<total;code++){
  long long q=code;int co[8]={};array<int,13> x{};
  for(int i=0;i<dim;i++){co[i]=q%13;q/=13;}
  bool nonzero=false;
  for(int i=0;i<dim;i++)if(co[i])nonzero=true;
  if(!nonzero)continue;
  for(int i=0;i<dim;i++)if(co[i])for(int v=0;v<13;v++)x[v]=(x[v]+co[i]*basis[i][v])%13;
  unsigned int seen=0;bool all=true;
  for(int v=0;v<13;v++){unsigned int bit=1u<<x[v];if(seen&bit){all=false;break;}seen|=bit;}
  if(all){out.inj=true;out.x=x;return out;}
 }
 return out;
}
struct CrossOpt{int z,w,x,y;};
struct Hit{bool found=false;int subsetMask=0;long long flat=-1;array<int,13> x{};vector<int> colors;int rank=0;};
int main(){
 vector<string> lines;ifstream fin("/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt");string line;
 while(getline(fin,line)){istringstream ss(line);int d;string sup;ss>>d>>sup;if(sup=="1fff")lines.push_back(line);}
 int zrow=0;istringstream ss(lines[zrow]);int d;string sup;ss>>d>>sup;int masks[11];for(int i=0;i<11;i++)ss>>masks[i];
 int vv[11][3];for(int i=0;i<11;i++){int k=0;for(int v=0;v<13;v++)if(masks[i]&(1<<v))vv[i][k++]=v;}
 bool cov[13][13]={};
 for(int i=0;i<11;i++)for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){cov[vv[i][a]][vv[i][b]]=cov[vv[i][b]][vv[i][a]]=true;}
 vector<CrossOpt> cro[11];
 for(int i=0;i<11;i++)for(int di=0;di<3;di++){
  int z=vv[i][di];vector<int> other;for(int u=0;u<3;u++)if(u!=di)other.push_back(vv[i][u]);
  int x=min(other[0],other[1]),y=max(other[0],other[1]);
  for(int w=0;w<13;w++)if(w!=z&&w!=x&&w!=y&&cov[z][w])cro[i].push_back({z,w,x,y});
 }
 vector<int> subsets;
 for(int i=0;i<11;i++)subsets.push_back(1<<i);
 subsets.insert(subsets.begin(),0);
 Hit best;long long examined=0,skipped=0,hitcnt=0,hitrank10=0,hitrank11=0;double st=omp_get_wtime();
 for(int smask:subsets){
  int nb[11],nd=0;long long total=1;
  for(int i=0;i<11;i++){nb[i]=(smask&(1<<i))?(int)cro[i].size():3;total*=nb[i];}
  cerr<<"subset "<<smask<<" total "<<total<<"\n";
  #pragma omp parallel for schedule(dynamic,1024)
  for(long long flat=0;flat<total;flat++){
   long long q=flat;int A[11][13]={};int xx[11],yy[11];
   for(int i=0;i<11;i++){
    int ch=q%nb[i];q/=nb[i];
    if(smask&(1<<i)){
     CrossOpt o=cro[i][ch];A[i][o.x]=1;A[i][o.y]=1;A[i][o.z]=12;A[i][o.w]=12;xx[i]=o.x;yy[i]=o.y;
    }else{
     int di=ch;int z=vv[i][di];vector<int> other;for(int u=0;u<3;u++)if(u!=di)other.push_back(vv[i][u]);
     int x=min(other[0],other[1]),y=max(other[0],other[1]);
     A[i][x]=1;A[i][y]=1;A[i][z]=11;xx[i]=x;yy[i]=y;
    }
   }
   LinSol sol=solveSys(A);
   #pragma omp atomic
   examined++;
   if(sol.skipped){
    #pragma omp atomic
    skipped++;
   }
   if(sol.inj){
    vector<int> colors(11);for(int i=0;i<11;i++)colors[i]=(sol.x[xx[i]]+sol.x[yy[i]])%13;
    bool proper=true;
    for(int i=0;i<11&&proper;i++)for(int j=i+1;j<11;j++)if((masks[i]&masks[j])&&colors[i]==colors[j]){proper=false;break;}
    if(proper){
     #pragma omp critical
     if(!best.found){best.found=true;best.subsetMask=smask;best.flat=flat;best.x=sol.x;best.colors=colors;best.rank=sol.rank;}
     #pragma omp atomic
     hitcnt++;
     if(sol.rank==10){
      #pragma omp atomic
      hitrank10++;
     }else if(sol.rank==11){
      #pragma omp atomic
      hitrank11++;
     }
    }
   }
  }
 }
 cerr<<"done time "<<omp_get_wtime()-st<<" examined "<<examined<<" skipped "<<skipped<<" hits "<<hitcnt<<" rank10 "<<hitrank10<<" rank11 "<<hitrank11<<"\n";
 if(best.found){
  cout<<"HIT subset "<<best.subsetMask<<" flat "<<best.flat<<" rank "<<best.rank<<" x";for(int v:best.x)cout<<" "<<v;cout<<" colors";for(int c:best.colors)cout<<" "<<c;cout<<"\n";
 }else cout<<"MISS examined "<<examined<<" skipped "<<skipped<<"\n";
}
