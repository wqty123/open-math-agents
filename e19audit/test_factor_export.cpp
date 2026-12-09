#include <bits/stdc++.h>
#include <omp.h>
using namespace std;const int n=13;
vector<vector<pair<int,int>>> factors;
bool forest(const vector<int>&vs,const vector<pair<int,int>>&es){
 int adj[13][13]={},deg[13]={};for(auto [u,v]:es){adj[u][deg[u]++]=v;adj[v][deg[v]++]=u;}int state[13]={};
 function<bool(int,int)> dfs=[&](int u,int p){state[u]=1;for(int ii=0;ii<deg[u];ii++){int v=adj[u][ii];if(v==p)continue;if(state[v]==1)return false;if(!state[v]&&!dfs(v,u))return false;}state[u]=2;return true;};
 for(int v:vs)if(!state[v]&&!dfs(v,-1))return false;return true;
}
bool colorrec(const vector<int>&adj,vector<int>&col,int k){
 int m=adj.size(),best=-1,bs=-1,bd=-1;
 for(int v=0;v<m;v++)if(col[v]<0){int mask=0,cnt=0;for(int u=0;u<m;u++)if((adj[v]>>u)&1&&col[u]>=0&&!(mask&(1<<col[u]))){mask|=1<<col[u];cnt++;}int dg=__builtin_popcount((unsigned)adj[v]);if(cnt>bs||(cnt==bs&&dg>bd)){best=v;bs=cnt;bd=dg;}}
 if(best<0)return true;int forbid=0;for(int u=0;u<m;u++)if((adj[best]>>u)&1&&col[u]>=0)forbid|=1<<col[u];
 for(int c=0;c<k;c++)if(!(forbid&(1<<c))){col[best]=c;if(colorrec(adj,col,k))return true;}col[best]=-1;return false;
}
int main(int argc,char**argv){
 string path=argc>1?argv[1]:"/home/ubuntu/non5_d678.txt";
 for(int r=0;r<n;r++){vector<pair<int,int>> f;for(int i=1;i<=6;i++){int a=(r+i)%n,b=(r-i+n)%n;if(a>b)swap(a,b);f.push_back({a,b});}factors.push_back(f);}
 ifstream in(path);string line;vector<vector<int>> cfgs;while(getline(in,line)){istringstream is(line);int d,sup;is>>d>>hex>>sup>>dec;vector<int> ms;int x;while(is>>x)ms.push_back(x);cfgs.push_back(ms);}
 vector<int> bad;long long kdist[12]={};vector<string> witnessLines(cfgs.size());
 #pragma omp parallel for schedule(dynamic)
 for(int qi=0;qi<(int)cfgs.size();qi++){
  auto ms=cfgs[qi];int m=ms.size();vector<int> adjm(m,0);
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(ms[i]&ms[j]){adjm[i]|=1<<j;adjm[j]|=1<<i;}
  int k=0;vector<int> col;
  for(int kk=5;kk<=m;kk++){vector<int> tc(m,-1);if(colorrec(adjm,tc,kk)){k=kk;col=tc;break;}}
  if(!k){
   #pragma omp critical
   bad.push_back(qi);continue;
  }
  #pragma omp atomic
  kdist[k]++;
  int Sm[11]={};for(int i=0;i<m;i++)Sm[col[i]]|=ms[i];
  bool cov[13][13]={};int pd[13]={};for(int z=0;z<m;z++){vector<int> vv;for(int x=0;x<n;x++)if((ms[z]>>x)&1)vv.push_back(x);for(int a=0;a<(int)vv.size();a++)for(int b=a+1;b<(int)vv.size();b++)cov[vv[a]][vv[b]]=cov[vv[b]][vv[a]]=1;}
  vector<pair<int,int>> pairs;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!cov[i][j]){pairs.push_back({i,j});pd[i]++;pd[j]++;}
  int perm[11];bool found=false;int bestperm[11]={};
  function<bool(int,int)> rec=[&](int c,int used)->bool{
   if(c==k){
    int deg[13]={};bool selset[13][13]={};vector<pair<int,int>> sel;
    for(int cc=0;cc<k;cc++)for(auto e:factors[perm[cc]]){if(cov[e.first][e.second])continue;if((Sm[cc]>>e.first)&1||(Sm[cc]>>e.second)&1)continue;sel.push_back(e);selset[e.first][e.second]=selset[e.second][e.first]=1;deg[e.first]++;deg[e.second]++;}
    int res[13];for(int v=0;v<n;v++){res[v]=pd[v]-deg[v];if(k+res[v]>13)return false;}
    vector<int> sat;vector<pair<int,int>> red;for(int v=0;v<n;v++)if(k+res[v]==13)sat.push_back(v);for(auto e:pairs)if(!selset[e.first][e.second]&&binary_search(sat.begin(),sat.end(),e.first)&&binary_search(sat.begin(),sat.end(),e.second))red.push_back(e);
    bool okf=forest(sat,red);if(okf)for(int z=0;z<k;z++)bestperm[z]=perm[z];return okf;
   }
   for(int x=0;x<13;x++)if(!(used&(1<<x))){perm[c]=x;if(rec(c+1,used|(1<<x)))return true;}
   return false;
  };
  found=rec(0,0);
  if(found){ostringstream os;os<<k;for(int z=0;z<m;z++)os<<" "<<col[z];for(int z=0;z<k;z++)os<<" "<<bestperm[z];witnessLines[qi]=os.str();}
  if(!found){
   #pragma omp critical
   bad.push_back(qi);
  }
 }
 ofstream wout(path+".factwit");for(auto &x:witnessLines)wout<<x<<"\n";printf("cfgs %zu failures %zu kdist",cfgs.size(),bad.size());for(int i=5;i<=11;i++)printf(" %d:%lld",i,kdist[i]);printf("\n");
 if(bad.size()){printf("firstbad");for(int i=0;i<min(20,(int)bad.size());i++)printf(" %d",bad[i]);printf("\n");}
}
