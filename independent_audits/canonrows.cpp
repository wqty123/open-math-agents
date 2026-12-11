#include <bits/stdc++.h>
using namespace std;
static inline uint64_t splitmix(uint64_t x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
static inline uint64_t combine(uint64_t a,uint64_t b){return splitmix(a ^ splitmix(b+0x9e3779b97f4a7c15ULL));}
vector<uint64_t> wlcol(const vector<int>& ms){
 int nb=ms.size(); vector<int> rep(13,0); vector<vector<int>> adj(13+nb);
 for(int bi=0;bi<nb;bi++){int m=ms[bi];for(int v=0;v<13;v++)if(m>>v&1){rep[v]++;adj[v].push_back(13+bi);adj[13+bi].push_back(v);}}
 vector<uint64_t> col(13+nb),nc(13+nb);
 for(int v=0;v<13;v++)col[v]=splitmix(rep[v]);
 for(int bi=0;bi<nb;bi++){int sz=__builtin_popcount(ms[bi]);col[13+bi]=splitmix(1000+sz);}
 vector<uint64_t> ns;
 for(int it=0;it<8;it++){
  bool same=true;
  for(int x=0;x<13+nb;x++){
   ns.clear();for(int y:adj[x])ns.push_back(col[y]);sort(ns.begin(),ns.end());
   uint64_t z=col[x];for(uint64_t y:ns)z=combine(z,y);
   nc[x]=splitmix(z ^ (0x1234567ULL+it));if(nc[x]!=col[x])same=false;
  }
  col.swap(nc);if(same)break;
 }
 return col;
}
struct CanonRes{vector<int> blocks;uint64_t h1,h2;long perms;};
CanonRes canonrow(const vector<int>& ms){
 auto col=wlcol(ms);
 vector<int> verts(13);iota(verts.begin(),verts.end(),0);
 sort(verts.begin(),verts.end(),[&](int a,int b){if(col[a]!=col[b])return col[a]<col[b];return a<b;});
 // contiguous groups of equal WL color in sorted order
 vector<vector<int>> groups;
 for(int i=0;i<13;){int j=i;while(j<13&&col[verts[j]]==col[verts[i]])j++;vector<int>g(verts.begin()+i,verts.begin()+j);sort(g.begin(),g.end());groups.push_back(g);i=j;}
 vector<int> best;bool have=false;long perms=0;
 vector<int> order;order.reserve(13);
 function<void(int)> rec=[&](int gi){
  if(gi==(int)groups.size()){
   perms++;
   int posof[13];for(int p=0;p<13;p++)posof[order[p]]=p;
   vector<int> mp;mp.reserve(ms.size());
   for(int m:ms){int z=0;for(int v=0;v<13;v++)if(m>>v&1)z|=1<<posof[v];mp.push_back(z);}
   sort(mp.begin(),mp.end());
   if(!have||mp<best){best=mp;have=true;}
   return;
  }
  auto g=groups[gi];
  sort(g.begin(),g.end());
  do{
   for(int v:g)order.push_back(v);
   rec(gi+1);
   for(size_t k=0;k<g.size();k++)order.pop_back();
  }while(next_permutation(g.begin(),g.end()));
 };
 rec(0);
 uint64_t h1=0,h2=0;
 for(int x:best){h1=combine(h1,x);h2=combine(h2,x+0xabcdef);}
 return {best,h1,h2,perms};
}
vector<int> parse(const string& line){istringstream in(line);string d,s;in>>d>>s;vector<int>ms;int x;while(in>>x)ms.push_back(x);return ms;}
int main(int argc,char**argv){
 if(argc>1&&string(argv[1])=="one"){
  string target="11 1fff 7 25 98 161 266 1552 6656 146 321 304 84";
  auto z=canonrow(parse(target));cerr<<"canon";for(int x:z.blocks)cerr<<" "<<x;cerr<<" perms "<<z.perms<<" h "<<hex<<z.h1<<" "<<z.h2<<dec<<"\n";
  return 0;
 }
 ifstream f("/home/ubuntu/biglines_K5_d11.txt");string line;vector<vector<int>> out;long n=0,permssum=0,maxperms=0;
 while(getline(f,line)){istringstream in(line);string d,s;in>>d>>s;if(s!="1fff")continue;auto z=canonrow(parse(line));out.push_back(z.blocks);permssum+=z.perms;maxperms=max(maxperms,z.perms);n++;}
 sort(out.begin(),out.end());ofstream o("/tmp/depth11_support13_canonrows.txt");for(auto z:out){for(size_t q=0;q<z.size();q++){if(q)o<<" ";o<<z[q];}o<<"\n";}
 long dup=0;for(size_t i=1;i<out.size();i++)if(out[i]==out[i-1])dup++;
 cerr<<"rows "<<n<<" unique "<<out.size()-dup<<" duplicate_extra "<<dup<<" permssum "<<permssum<<" maxperms "<<maxperms<<"\n";
}
