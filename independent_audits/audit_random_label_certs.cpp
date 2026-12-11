#include <bits/stdc++.h>
using namespace std;
static double nowt(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(){
 ifstream fin("/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt");
 ifstream bin("/tmp/random_label_terminal_certs.bin",ios::binary);
 string line;long long rows=0,bad=0;double st=nowt();map<string,long long> errs;
 auto err=[&](string s){errs[s]++;};
 while(getline(fin,line)){
  istringstream ss(line);int d;string sup;ss>>d>>sup;if(sup!="1fff")continue;
  int masks[11];for(int i=0;i<11;i++)ss>>masks[i];
  unsigned char buf[12];bin.read((char*)buf,12);
  if(!bin){err("eof");break;}
  int vals[24];for(int i=0;i<12;i++){vals[2*i]=buf[i]>>4;vals[2*i+1]=buf[i]&15;}
  int x[13],col[11];for(int i=0;i<13;i++)x[i]=vals[i];for(int i=0;i<11;i++)col[i]=vals[13+i];
  bool ok=true;
  int seenlabel=0;for(int i=0;i<13;i++){if(x[i]<0||x[i]>=13){err("labelrange");ok=false;}else seenlabel|=1<<x[i];}
  if(seenlabel!=8191){err("labelnotperm");ok=false;}
  int inv[13];for(int i=0;i<13;i++)inv[x[i]]=i;
  int vv[11][3];
  for(int i=0;i<11;i++){int k=0;for(int v=0;v<13;v++)if(masks[i]>>v&1)vv[i][k++]=v;if(k!=3){err("nottriple");ok=false;}}
  int cov[13]={};
  for(int i=0;i<11;i++)for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)cov[vv[i][a]]|=1<<vv[i][b];
  // vertex-level safety of assigned block color
  for(int i=0;i<11;i++){
   int c=col[i];if(c<0||c>=13){err("colorrange");ok=false;continue;}
   for(int z=0;z<3;z++){
    int v=vv[i][z];int pv=inv[(c-x[v]+26)%13];
    if(pv!=v&&!(cov[v]&(1<<pv))){err("unsafe");ok=false;}
   }
  }
  // properness on intersecting large blocks
  for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)if((masks[i]&masks[j])&&col[i]==col[j]){err("improper");ok=false;}
  // The safe-list theorem does not make large blocks themselves cover extra pairs.  Rather,
  // P is the fixed complement of the internal large-block pairs, and each pair edge already has
  // round-robin color xu+xv.  Validate that complement cardinality/support semantics here.
  int internal[13][13]={};
  for(int i=0;i<11;i++)for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)internal[vv[i][a]][vv[i][b]]=internal[vv[i][b]][vv[i][a]]=1;
  int residual=0;
  for(int a=0;a<13;a++)for(int b=a+1;b<13;b++)if(!internal[a][b])residual++;
  if(residual!=45){err("residualcount");ok=false;}
  rows++;bad+=!ok;
  if(!ok&&bad<=3)cerr<<"badrow "<<rows-1<<" "<<line<<"\n";
 }
 cerr<<"rows "<<rows<<" bad "<<bad<<" time "<<nowt()-st<<" errors";
 for(auto &z:errs)cerr<<" "<<z.first<<":"<<z.second;
 cerr<<"\n";
}
