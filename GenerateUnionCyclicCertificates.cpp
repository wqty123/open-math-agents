#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
static inline uint16_t transW(uint16_t m,uint64_t w){uint16_t r=0;for(int x=0;x<13;x++)if(m>>x&1)r|=1<<((w>>(5*x))&31);return r;}
struct TE{unsigned p;unsigned short cand;unsigned char childcost,support,k,maxsz,dense;};
int main(){
 ifstream ci("/tmp/d13mp002_sicm_cyclic.bin",ios::binary);vector<char> cb((istreambuf_iterator<char>(ci)),{});uint32_t rowsn,np;memcpy(&rowsn,cb.data()+8,4);memcpy(&np,cb.data()+12,4);vector<uint64_t> ws(np);for(uint32_t i=0;i<np;i++)memcpy(&ws[i],cb.data()+16+8*i,8);
 ifstream si("/tmp/internalstream/full_scanstream_internal.bin",ios::binary);vector<char> sb((istreambuf_iterator<char>(si)),{});size_t pos=4;const int N=1147086;vector<array<uint16_t,11>> rows(N);vector<uint8_t> dep(N);vector<uint32_t> par(N,0xffffffff);vector<uint16_t> dc(N);
 for(int z=0;z<N;z++){
  uint32_t cnt;memcpy(&cnt,sb.data()+pos+6,4);pos+=10;
  for(uint32_t q=0;q<cnt;q++){
   char *r=sb.data()+pos+24*q;uint8_t typ=r[6];if(typ==0){uint16_t ca;memcpy(&ca,r+4,2);uint32_t tg;memcpy(&tg,r+8,4);if(tg<N){par[tg]=z;dc[tg]=ca;dep[tg]=dep[z]+1;}}
  }
  pos+=24ull*cnt;
 }
 for(int i=1;i<N;i++)if(par[i]!=0xffffffff){int p=par[i],k=dep[p];copy_n(rows[p].begin(),k,rows[i].begin());rows[i][k]=dc[i];sort(rows[i].begin(),rows[i].begin()+k+1);}
 vector<int> iscope;
 for(int z=0;z<N;z++){int u=0;for(int i=0;i<dep[z];i++)u|=rows[z][i];if(__builtin_popcount(u)>=12)iscope.push_back(z);}
 ifstream ti("/tmp/internalstream/terminal_edges_internal.bin",ios::binary);ti.seekg(4);vector<TE> tes;while(true){TE e;ti.read((char*)&e,sizeof(e));if(!ti)break;if(e.support>=12)tes.push_back(e);}
 cerr<<"scopes internal "<<iscope.size()<<" terminalSupport12 "<<tes.size()<<"\n";
 auto testone=[&](const array<uint16_t,11>&ms,int k,uint32_t p,int8_t outass[11])->bool{
  uint16_t bs[11];for(int i=0;i<k;i++)bs[i]=transW(ms[i],ws[p]);
  uint16_t cov[13]={};
  for(int ii=0;ii<k;ii++){int m=bs[ii];int vs[5],nv=0;for(int x=0;x<13;x++)if(m>>x&1)vs[nv++]=x;for(int a=0;a<nv;a++)for(int b=a+1;b<nv;b++){cov[vs[a]]|=1<<vs[b];cov[vs[b]]|=1<<vs[a];}}
  uint16_t av[11];
  for(int ii=0;ii<k;ii++){int a=0,m=bs[ii];for(int c=0;c<13;c++){bool okc=true;for(int x=0;x<13;x++)if(m>>x&1){int z=(c+13-x)%13;if(z!=x&&!(cov[x]>>z&1)){okc=false;break;}}if(okc)a|=1<<c;}av[ii]=a;}
  int8_t ass[11];for(int i=0;i<k;i++)ass[i]=-1;
  for(int i=0;i<k;i++){int used=0;for(int j=0;j<k;j++)if(j!=i&&ass[j]>=0&&(bs[i]&bs[j]))used|=1<<ass[j];int aa=av[i]&~used;if(!aa)return false;ass[i]=__builtin_ctz((unsigned)(aa&-aa));}
  for(int i=0;i<k;i++)outass[i]=ass[i];
  return true;
 };
 auto solve=[&](vector<array<uint16_t,11>>&fams,vector<int>&ks,const string&outname,const string&label){
  int n=fams.size();vector<int> hit(n,-1);vector<uint64_t> packed(n,0);atomic<int> fail{0};
  #pragma omp parallel for schedule(dynamic,256)
  for(int z=0;z<n;z++){
   for(uint32_t p=0;p<np;p++){int8_t ass[11]={};if(testone(fams[z],ks[z],p,ass)){hit[z]=p;uint64_t q=0;for(int ii=0;ii<ks[z];ii++)q|=(uint64_t)(unsigned char)ass[ii]<<(5*ii);packed[z]=q;break;}}
   if(hit[z]<0)fail++;
  }
  int found=0,maxp=0;double sum=0;for(int x:hit)if(x>=0){found++;sum+=x;maxp=max(maxp,x);}
  cout<<label<<" tested "<<n<<" found "<<found<<" fail "<<fail.load()<<" maxperm "<<maxp<<" mean "<<(found?sum/found:0)<<"\n";
  ofstream po(outname,ios::binary);for(int z=0;z<n;z++){uint16_t v=(uint16_t)(hit[z]<0?65535:hit[z]);po.write((char*)&v,2);po.write((char*)&packed[z],8);}
  return fail.load();
 };
 vector<array<uint16_t,11>> tfam(tes.size());vector<int> tk(tes.size());
 for(int z=0;z<(int)tes.size();z++){TE e=tes[z];int d=dep[e.p];copy_n(rows[e.p].begin(),d,tfam[z].begin());tfam[z][d]=e.cand;sort(tfam[z].begin(),tfam[z].begin()+d+1);tk[z]=d+1;}
 int badt=solve(tfam,tk,"/tmp/unified_terminal_support12_cyclic_certificates.bin","terminalSupport12");
 vector<array<uint16_t,11>> ifam(iscope.size());vector<int> ik(iscope.size());
 for(int z=0;z<(int)iscope.size();z++){int id=iscope[z];copy_n(rows[id].begin(),dep[id],ifam[z].begin());ik[z]=dep[id];}
 int badi=solve(ifam,ik,"/tmp/internal_support12_cyclic_certificates.bin","internalSupport12");
 return badt+badi?1:0;
}
