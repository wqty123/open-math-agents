#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
struct Res{long long n=0,largebad=0,allpaircore=0,pairmissing=0,maxmissing=0;};
int main(int argc,char**argv){
 string path=argv[1];ifstream in(path);vector<vector<int>> cfgs;string line;
 while(getline(in,line)){istringstream is(line);int d,sup;is>>d>>hex>>sup>>dec;vector<int> ms;int x;while(is>>x)ms.push_back(x);cfgs.push_back(ms);}
 Res gr{};
 #pragma omp parallel
 {
  Res lr{};
  #pragma omp for nowait
  for(int qi=0;qi<(int)cfgs.size();qi++){
   auto ms=cfgs[qi];int m=ms.size();bool cov[13][13]={};
   vector<pair<int,int>> ee;
   for(int z=0;z<m;z++){int vv[5],c=0;for(int v=0;v<13;v++)if(ms[z]>>v&1)vv[c++]=v;for(int i=0;i<c;i++)for(int j=i+1;j<c;j++)cov[vv[i]][vv[j]]=cov[vv[j]][vv[i]]=1;}
   vector<pair<int,int>> pairs;for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)if(!cov[i][j])pairs.push_back({i,j});
   int E=m+pairs.size();
   vector<bitset<128>> adj(E);
   vector<int> verts[13]; // edge indices incident at vertex
   for(int z=0;z<m;z++)for(int v=0;v<13;v++)if(ms[z]>>v&1)verts[v].push_back(z);
   for(int z=0;z<(int)pairs.size();z++){verts[pairs[z].first].push_back(m+z);verts[pairs[z].second].push_back(m+z);}
   for(int v=0;v<13;v++)for(int a:verts[v])for(int b:verts[v])if(a!=b){adj[a][b]=1;}
   vector<int> deg(E);deque<int> st;vector<char> alive(E,1);
   for(int i=0;i<E;i++){deg[i]=adj[i].count();if(deg[i]<13)st.push_back(i);}
   while(!st.empty()){int x=st.front();st.pop_front();if(!alive[x])continue;alive[x]=0;for(int y=0;y<E;y++)if(alive[y]&&adj[x][y]){deg[y]--;if(deg[y]==12)st.push_back(y);}}
   lr.n++;bool lb=false;for(int z=0;z<m;z++)if(!alive[z])lb=true;
   int pm=0;for(int z=m;z<E;z++)if(!alive[z])pm++;
   if(lb)lr.largebad++;
   if(pm==0)lr.allpaircore++;else lr.pairmissing++;
   lr.maxmissing=max(lr.maxmissing,(long long)pm);
  }
  #pragma omp critical
  {gr.n+=lr.n;gr.largebad+=lr.largebad;gr.allpaircore+=lr.allpaircore;gr.pairmissing+=lr.pairmissing;gr.maxmissing=max(gr.maxmissing,lr.maxmissing);}
 }
 cout<<"n "<<gr.n<<" largebad "<<gr.largebad<<" allpaircore "<<gr.allpaircore<<" pairmissing "<<gr.pairmissing<<" maxmissing "<<gr.maxmissing<<"\n";
}
