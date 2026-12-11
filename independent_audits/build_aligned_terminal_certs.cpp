#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
static inline uint64_t splitmix(uint64_t x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111eb;return x^(x>>31);}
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
struct CanonPos{vector<int> blocks;int pos[13];};
CanonPos canonrowpos(const vector<int>& ms){
 auto col=wlcol(ms);
 vector<int> verts(13);iota(verts.begin(),verts.end(),0);
 sort(verts.begin(),verts.end(),[&](int a,int b){if(col[a]!=col[b])return col[a]<col[b];return a<b;});
 vector<vector<int>> groups;
 for(int i=0;i<13;){int j=i;while(j<13&&col[verts[j]]==col[verts[i]])j++;vector<int>g(verts.begin()+i,verts.begin()+j);sort(g.begin(),g.end());groups.push_back(g);i=j;}
 CanonPos res;bool have=false;
 vector<int> order;order.reserve(13);
 function<void(int)> rec=[&](int gi){
  if(gi==(int)groups.size()){
   int posof[13];for(int p=0;p<13;p++)posof[order[p]]=p;
   vector<int> mp;mp.reserve(ms.size());
   for(int m:ms){int z=0;for(int v=0;v<13;v++)if(m>>v&1)z|=1<<posof[v];mp.push_back(z);}
   sort(mp.begin(),mp.end());
   if(!have||mp<res.blocks){res.blocks=mp;for(int q=0;q<13;q++)res.pos[q]=posof[q];have=true;}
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
 return res;
}
static inline int supportbits(const vector<int>& ms){int u=0;for(int m:ms)u|=m;return __builtin_popcount((unsigned)u);}
static inline int transformMask(int m,int mp[13]){int z=0;for(int v=0;v<13;v++)if(m>>v&1)z|=1<<mp[v];return z;}
static inline void unpackcert(const unsigned char*buf,int x[13],int col[11]){
 int vals[24];for(int i=0;i<12;i++){vals[2*i]=buf[i]>>4;vals[2*i+1]=buf[i]&15;}
 for(int i=0;i<13;i++)x[i]=vals[i];for(int i=0;i<11;i++)col[i]=vals[13+i];
}
static inline void packcert(const int x[13],const int col[11],unsigned char*buf){
 int vals[24];for(int i=0;i<13;i++)vals[i]=x[i];for(int i=0;i<11;i++)vals[13+i]=col[i];
 for(int i=0;i<12;i++)buf[i]=(vals[2*i]<<4)|vals[2*i+1];
}
int main(){
 double st=omp_get_wtime();
 vector<vector<int>> brows;
 ifstream fin("/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt");string line;
 while(getline(fin,line)){
  istringstream ss(line);int d;string sup;ss>>d>>sup;if(sup!="1fff")continue;
  vector<int> ms(11);for(int i=0;i<11;i++)ss>>ms[i];brows.push_back(ms);
 }
 int n=brows.size();vector<CanonPos> bc(n);
 #pragma omp parallel for schedule(dynamic,100)
 for(int i=0;i<n;i++)bc[i]=canonrowpos(brows[i]);
 cerr<<"big canon "<<n<<" time "<<omp_get_wtime()-st<<"\n";
 vector<vector<int>> crows;vector<int> cindex;int ncall=0;
 vector<unsigned short> buf(11);
 ifstream cb("/tmp/revclosure/exact5_closure_d11.rows.bin",ios::binary);
 while(cb.read((char*)buf.data(),22)){
  vector<int> ms(buf.begin(),buf.end());
  if(supportbits(ms)==13){crows.push_back(ms);cindex.push_back(ncall);}
  ncall++;
 }
 int m=crows.size();vector<CanonPos> cc(m);
 #pragma omp parallel for schedule(dynamic,100)
 for(int i=0;i<m;i++)cc[i]=canonrowpos(crows[i]);
 cerr<<"closure canon support13 "<<m<<" of "<<ncall<<" time "<<omp_get_wtime()-st<<"\n";
 map<vector<int>,int> cbykey;int dup=0;
 for(int i=0;i<m;i++){auto r=cbykey.emplace(cc[i].blocks,i);if(!r.second)dup++;}
 cerr<<"keys "<<cbykey.size()<<" dup "<<dup<<"\n";
 // load aligned rows and canonical->aligned witnesses
 vector<array<unsigned short,11>> arows(ncall);
 ifstream ab("/tmp/alignedpkg/aligned_closure_d11.rows.bin",ios::binary);
 for(int i=0;i<ncall;i++)ab.read((char*)arows[i].data(),22);
 vector<uint64_t> av(ncall),abl(ncall);
 ifstream aw("/tmp/alignedpkg/aligned_witness_d11.bin",ios::binary);
 for(int i=0;i<ncall;i++){
  uint64_t x,y;aw.read((char*)&x,8);aw.read((char*)&y,8);av[i]=x;abl[i]=y;
 }
 // load original filtered-row certificates
 vector<unsigned char> certs(n*12);
 ifstream cf("/tmp/random_label_terminal_certs.bin",ios::binary);cf.read((char*)certs.data(),certs.size());
 vector<unsigned char> dense(ncall*12,0);
 int hit=0,miss=0,transbad=0,inverseused=0;
 vector<unsigned int> certrow_to_closure(n,0xffffffffU);
 for(int i=0;i<n;i++){
  auto it=cbykey.find(bc[i].blocks);
  if(it==cbykey.end()){miss++;continue;}
  int sub=it->second,ci=cindex[sub];hit++;certrow_to_closure[i]=ci;
  // compose big vertex -> closure vertex -> aligned vertex
  int invA[13];for(int v=0;v<13;v++)invA[cc[sub].pos[v]]=v;
  int b2c[13];for(int v=0;v<13;v++)b2c[v]=invA[bc[i].pos[v]];
  int b2a[13];for(int v=0;v<13;v++)b2a[v]=(av[ci]>>(4*b2c[v]))&15;
  // transform big blocks into aligned-row positions
  int blockpos[11];bool ok=true;int used=0;
  for(int bi=0;bi<11;bi++){
   int am=transformMask(brows[i][bi],b2a);int pos=-1;
   for(int j=0;j<11;j++)if((int)arows[ci][j]==am)pos=j;
   if(pos<0){ok=false;break;}
   blockpos[bi]=pos;used|=1<<pos;
  }
  if(!ok||used!=2047){transbad++;continue;}
  int x[13],col[11],y[13],ycol[11];
  unpackcert(certs.data()+12*i,x,col);
  for(int v=0;v<13;v++)y[b2a[v]]=x[v];
  for(int bi=0;bi<11;bi++)ycol[blockpos[bi]]=col[bi];
  packcert(y,ycol,dense.data()+12*ci);
 }
 ofstream bout("/tmp/random_label_terminal_certs_aligned_dense.bin",ios::binary);bout.write((char*)dense.data(),dense.size());
 ofstream mp("/tmp/d11s13_certrow_to_closure.bin",ios::binary);mp.write((char*)certrow_to_closure.data(),4*n);
 cerr<<"transport hit "<<hit<<" miss "<<miss<<" transbad "<<transbad<<" time "<<omp_get_wtime()-st<<"\n";
}
