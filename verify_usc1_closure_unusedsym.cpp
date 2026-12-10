#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static const int NV=13,MAXD=11,MAXN=24;
using u64=unsigned long long;

static inline u64 mix(u64 h,u64 x){h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;}
static inline int costof(int s){return s==3?2:s==4?5:9;}
static inline bitset<256> pairbits(int mask){
 bitset<256> pb;
 for(int a=0;a<NV;a++)if(mask>>a&1)for(int b=a+1;b<NV;b++)if(mask>>b&1)pb[a*NV+b]=1;
 return pb;
}
struct Config{
 array<int,MAXD> b{};
 int d=0,cost=0,supportMask=0;
};

static bool colorableK(const array<int,MAXD>& blocks,int d,int K){
 array<bitset<MAXD>,MAXD> adj{};
 for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(blocks[i]&blocks[j]){adj[i][j]=1;adj[j][i]=1;}
 vector<int> color(d,-1);int colored=0;
 function<bool()> bt=[&]()->bool{
  if(colored==d)return true;
  int best=-1,bs=-1,bd=-1;
  for(int v=0;v<d;v++)if(color[v]<0){
   int forbidden=0;
   for(int u=0;u<d;u++)if(adj[v][u]&&color[u]>=0)forbidden|=1<<color[u];
   int sc=__builtin_popcount((unsigned)forbidden),dg=(int)adj[v].count();
   if(sc>bs||(sc==bs&&dg>bd)){best=v;bs=sc;bd=dg;}
  }
  int v=best;if(bs>=K)return false;
  int forbidden=0;
  for(int u=0;u<d;u++)if(adj[v][u]&&color[u]>=0)forbidden|=1<<color[u];
  for(int c=0;c<K;c++)if(!(forbidden>>c&1)){
   color[v]=c;colored++;
   if(bt())return true;
   colored--;color[v]=-1;
  }
  return false;
 };
 return bt();
}


static bool blocksConnected(const Config&q){
 if(q.d<=1)return true;
 int adj[MAXD]={};
 for(int i=0;i<q.d;i++)for(int j=i+1;j<q.d;j++)if(q.b[i]&q.b[j]){adj[i]|=1<<j;adj[j]|=1<<i;}
 int seen=1;
 while(true){
  int add=0;for(int i=0;i<q.d;i++)if(seen>>i&1)add|=adj[i];
  int ns=seen|add;if(ns==seen)break;seen=ns;
 }
 return seen==(1<<q.d)-1;
}

// Isomorphism invariant for the vertex/block incidence hypergraph. It is deliberately
// incomplete: collisions only cost extra exact isomorphism tests.
static u64 invariantHG(const Config&q){
 int d=q.d;
 int bd[NV]={},gdeg[MAXD]={};
 vector<array<int,8>> vs(NV);
 for(int v=0;v<NV;v++)vs[v]={};
 vector<array<int,13>> bs(d);
 for(int i=0;i<d;i++)bs[i]={};
 // basic incidence counts and intersection degrees
 for(int i=0;i<d;i++)for(int v=0;v<NV;v++)if(q.b[i]>>v&1)bd[v]++;
 for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(q.b[i]&q.b[j]){gdeg[i]++;gdeg[j]++;}
 // primal vertex signature: incident block sizes and intersection degrees
 for(int v=0;v<NV;v++){
  int z=0;vs[v][z++]=bd[v];
  for(int i=0;i<d;i++)if(q.b[i]>>v&1){
   vs[v][z++]=__builtin_popcount((unsigned)q.b[i])*16+gdeg[i];
  }
  sort(vs[v].begin()+1,vs[v].begin()+z);
  while(z<8)vs[v][z++]=0;
 }
 sort(vs.begin(),vs.end());
 // block signature: size, intersection degree, neighboring block sizes/degrees
 for(int i=0;i<d;i++){
  int z=0;bs[i][z++]=__builtin_popcount((unsigned)q.b[i]);bs[i][z++]=gdeg[i];
  for(int j=0;j<d;j++)if(i!=j&&(q.b[i]&q.b[j]))bs[i][z++]=__builtin_popcount((unsigned)q.b[j])*16+gdeg[j];
  sort(bs[i].begin()+2,bs[i].begin()+z);
  while(z<13)bs[i][z++]=0;
 }
 sort(bs.begin(),bs.end());
 // small global counts: block-size multiset and triangles in intersection graph
 vector<int> sz;for(int i=0;i<d;i++)sz.push_back(__builtin_popcount((unsigned)q.b[i]));sort(sz.begin(),sz.end());
 long long tri=0;
 for(int a=0;a<d;a++)for(int b=a+1;b<d;b++)if(q.b[a]&q.b[b])for(int c=b+1;c<d;c++)if((q.b[a]&q.b[c])&&(q.b[b]&q.b[c]))tri++;
 u64 h=0x84222325cbf29ce4ULL;
 h=mix(h,d);h=mix(h,tri);
 for(int x:sz)h=mix(h,x);
 for(auto &x:vs)for(int y:x)h=mix(h,y);
 for(auto &x:bs)for(int y:x)h=mix(h,y);
 return h;
}


static u64 invariantRefinedHG(const Config&q){
 int n=NV+q.d;u64 adj[MAXN]={};int col[MAXN]={};
 for(int i=0;i<NV;i++)col[i]=0;
 for(int j=0;j<q.d;j++){int x=NV+j;col[x]=1;for(int v=0;v<NV;v++)if(q.b[j]>>v&1){adj[x]|=1ull<<v;adj[v]|=1ull<<x;}}
 u64 val[MAXN],nv[MAXN];
 for(int i=0;i<n;i++)val[i]=mix(col[i]+17,__builtin_popcountll(adj[i])+1);
 for(int round=0;round<4;round++){
  for(int x=0;x<n;x++){
   vector<u64> z;z.push_back(val[x]);z.push_back(__builtin_popcountll(adj[x])+1000*col[x]);
   for(int y=0;y<n;y++)if(adj[x]>>y&1)z.push_back(val[y]);
   sort(z.begin(),z.end());u64 h=0x1234+round;
   for(auto a:z)h=mix(h,a);
   nv[x]=h;
  }
  for(int x=0;x<n;x++)val[x]=nv[x];
 }
 vector<u64> all(val,val+n);sort(all.begin(),all.end());u64 h=0x987654321;
 for(auto x:all)h=mix(h,x);
 return h;
}

static void build(const Config&h,int n,u64 adj[MAXN],int color[MAXN],int deg[MAXN]){
 for(int i=0;i<n;i++){adj[i]=0;color[i]=-1;deg[i]=0;}
 for(int i=0;i<NV;i++)color[i]=0;
 for(int j=0;j<h.d;j++){int x=NV+j;color[x]=1;
  for(int v=0;v<NV;v++)if(h.b[j]>>v&1){adj[x]|=1ull<<v;adj[v]|=1ull<<x;}
 }
 for(int i=0;i<n;i++)deg[i]=__builtin_popcountll(adj[i]);
}
static bool isoRec(int n,const u64 A[MAXN],const u64 B[MAXN],const int colA[MAXN],const int colB[MAXN],const int degA[MAXN],const int degB[MAXN],int mp[MAXN],u64 used,int mapped){
 if(mapped==n)return true;
 int best=-1,bestcnt=999;u64 bestcand=0;
 for(int x=0;x<n;x++)if(mp[x]<0){
  u64 cand=0;
  for(int y=0;y<n;y++)if(!(used>>y&1)&&colA[x]==colB[y]&&degA[x]==degB[y]){
   bool ok=true;
   for(int z=0;z<n&&ok;z++)if(mp[z]>=0){
    bool az=(A[x]>>z)&1,by=(B[y]>>mp[z])&1;
    if(az!=by)ok=false;
   }
   if(ok)cand|=1ull<<y;
  }
  int cnt=__builtin_popcountll(cand);
  if(cnt<bestcnt){bestcnt=cnt;best=x;bestcand=cand;if(cnt<=1)break;}
 }
 if(!bestcand)return false;
 int x=best;u64 cc=bestcand;
 while(cc){
  int y=__builtin_ctzll(cc);cc&=cc-1;
  mp[x]=y;
  if(isoRec(n,A,B,colA,colB,degA,degB,mp,used|(1ull<<y),mapped+1))return true;
  mp[x]=-1;
 }
 return false;
}
static bool isoHG(const Config&a,const Config&b){
 if(a.d!=b.d)return false;
 int n=NV+a.d;u64 A[MAXN],B[MAXN];int ca[MAXN],cb[MAXN],da[MAXN],db[MAXN];
 build(a,n,A,ca,da);build(b,n,B,cb,db);
 int mp[MAXN];for(int i=0;i<n;i++)mp[i]=-1;
 return isoRec(n,A,B,ca,cb,da,db,mp,0,0);
}

struct Layer{
 vector<Config> reps;
 unordered_map<u64,vector<int>> bucket;
 long long scans=0,isotests=0;
 bool add(const Config&q,u64 inv){
  auto &v=bucket[inv];
  for(int ix:v){scans++;bool exact=true;for(int z=0;z<q.d;z++)if(reps[ix].b[z]!=q.b[z]){exact=false;break;}if(exact)return false;isotests++;if(isoHG(reps[ix],q))return false;}
  v.push_back((int)reps.size());reps.push_back(q);return true;
 }
};


static void dumpRows(const string&fn,const vector<Config>&v){
 ofstream out(fn,ios::binary);
 for(auto q:v){
  sort(q.b.begin(),q.b.begin()+q.d);
  out.put((char)q.d);
  for(int i=0;i<q.d;i++){int x=q.b[i];out.put((char)(x&255));out.put((char)((x>>8)&255));}
 }
}


static bool validBasic(const Config&q){
 if(q.d<1||q.d>MAXD||q.cost>23)return false;
 bitset<256> used;
 for(int i=0;i<q.d;i++){
  int sz=__builtin_popcount((unsigned)q.b[i]);
  if(sz<3||sz>5)return false;
  if((pairbits(q.b[i])&used).any())return false;
  used|=pairbits(q.b[i]);
  if(i&&q.b[i]<=q.b[i-1])return false;
 }
 int rep[NV]={};
 for(int i=0;i<q.d;i++)for(int v=0;v<NV;v++)if(q.b[i]>>v&1)rep[v]++;
 for(int v=0;v<NV;v++)if(rep[v]>5)return false;
 for(int a=0;a<q.d;a++)for(int b=a+1;b<q.d;b++)if(q.b[a]&q.b[b])
 for(int c=b+1;c<q.d;c++)if((q.b[a]&q.b[c])&&(q.b[b]&q.b[c]))
 for(int d=c+1;d<q.d;d++)if((q.b[a]&q.b[d])&&(q.b[b]&q.b[d])&&(q.b[c]&q.b[d]))
 for(int e=d+1;e<q.d;e++)if((q.b[a]&q.b[e])&&(q.b[b]&q.b[e])&&(q.b[c]&q.b[e])&&(q.b[d]&q.b[e]))
 for(int f=e+1;f<q.d;f++)if((q.b[a]&q.b[f])&&(q.b[b]&q.b[f])&&(q.b[c]&q.b[f])&&(q.b[d]&q.b[f])&&(q.b[e]&q.b[f]))return false;
 return blocksConnected(q);
}

struct Index{
 vector<Config> reps;
 unordered_map<u64,vector<int>> bucket;
 void build(const vector<Config>&v){
  reps=v;
  for(int i=0;i<(int)v.size();i++)bucket[invariantRefinedHG(v[i])].push_back(i);
 }
 bool find(const Config&q,long long&scans,long long&isos)const{
  auto it=bucket.find(invariantRefinedHG(q));
  if(it==bucket.end())return false;
  for(int ix:it->second){
   scans++;
   bool exact=true;
   for(int z=0;z<q.d;z++)if(reps[ix].b[z]!=q.b[z]){exact=false;break;}
   if(exact)return true;
   isos++;
   if(isoHG(reps[ix],q))return true;
  }
  return false;
 }
};

static vector<Config> readRows(ifstream&in){
 uint32_t n;in.read((char*)&n,4);
 vector<Config> v;
 for(uint32_t z=0;z<n;z++){
  unsigned char dc;in.read((char*)&dc,1);
  Config q;q.d=dc;q.cost=0;q.supportMask=0;
  for(int i=0;i<q.d;i++){
   unsigned char lo,hi;in.read((char*)&lo,1);in.read((char*)&hi,1);
   int x=lo|(hi<<8);q.b[i]=x;q.supportMask|=x;
   int pc=__builtin_popcount((unsigned)x);q.cost+=pc==3?2:pc==4?5:9;
  }
  sort(q.b.begin(),q.b.begin()+q.d);
  v.push_back(q);
 }
 return v;
}

int main(int argc,char**argv){
 int K=5,maxd=11,nth=argc>1?atoi(argv[1]):8;
 omp_set_num_threads(nth);
 vector<int> subsets,ssz;
 for(int sz=3;sz<=5;sz++){
  vector<int> cur;function<void(int)> rec=[&](int st){
   if((int)cur.size()==sz){int mask=0;for(int v:cur)mask|=1<<v;subsets.push_back(mask);ssz.push_back(sz);return;}
   for(int x=st;x<NV;x++){cur.push_back(x);rec(x+1);cur.pop_back();}
  };rec(0);
 }
 vector<bitset<256>> subsetpairs(subsets.size());
 for(size_t i=0;i<subsets.size();i++)subsetpairs[i]=pairbits(subsets[i]);
 ifstream in("/home/ubuntu/unified_smart_census.bin",ios::binary);
 char magic[4];in.read(magic,4);
 if(string(magic,4)!="USC1"){cerr<<"bad magic\n";return 2;}
 vector<Index> parent(maxd+1),terminal(maxd+1);
 vector<vector<Config>> praw(maxd+1),traw(maxd+1);
 for(int d=1;d<=maxd;d++){
  praw[d]=readRows(in);traw[d]=readRows(in);
  parent[d].build(praw[d]);terminal[d].build(traw[d]);
 }
 long long badrows=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:badrows)
 for(int z=0;z<2*maxd;z++){
  int d=z/2+1,isterm=z%2;
  const vector<Config>&v=isterm?traw[d]:praw[d];
  long long bad=0;
  for(int i=0;i<(int)v.size();i++){
   const Config&q=v[i];
   bool ok=validBasic(q);
   if(ok&&i&&v[i-1].b==q.b)ok=false;
   if(ok){
    bool col=colorableK(q.b,q.d,K);
    if(isterm){
     if(col)ok=false;
    }else{
     if(!col||q.d==maxd)ok=false;
     int slack=23-q.cost;
     int rmax=maxd-q.d;
     if(slack/2<rmax)rmax=slack/2;
     if(rmax<1)ok=false;
     for(int ii=0;ii<q.d&&ok;ii++){
      int dg=0;for(int jj=0;jj<q.d;jj++)if(ii!=jj&&(q.b[ii]&q.b[jj]))dg++;
      if(dg+rmax<5)ok=false;
     }
     int horizonK=K-rmax;
     if(ok&&horizonK>=1&&horizonK<K&&colorableK(q.b,q.d,horizonK))ok=false;
    }
   }
   if(!ok)bad++;
  }
  badrows+=bad;
  #pragma omp critical
  cerr<<"validate depth "<<d<<(isterm?" terminal":" parent")<<" rows "<<v.size()<<" bad "<<bad<<"\n";
 }
 long long alltrans=0,allmissing=0,allscans=0,alliso=0;
 auto t0=chrono::steady_clock::now();
 for(int depth=1;depth<=maxd;depth++){
  const Index&par=parent[depth];
  long long ltrans=0,lmissing=0,lscans=0,liso=0;
  #pragma omp parallel for schedule(dynamic,16) reduction(+:ltrans,lmissing,lscans,liso)
  for(int pi=0;pi<(int)par.reps.size();pi++){
   const Config&p=par.reps[pi];
   bitset<256> usedp;for(int i=0;i<p.d;i++)usedp|=pairbits(p.b[i]);
   for(size_t si=0;si<subsets.size();si++){
    int mask=subsets[si],sz=ssz[si],co=costof(sz);
    if(p.cost+co>23)continue;
    if((subsetpairs[si]&usedp).any())continue;
    int unusedMask=(~p.supportMask)&8191;
    int uu=mask&unusedMask;
    if(uu){
     int need=__builtin_popcount((unsigned)uu),first=0,tmp=unusedMask;
     for(int z=0;z<need;z++){int bit=tmp&-tmp;first|=bit;tmp-=bit;}
     if(uu!=first)continue;
    }
    Config q=p;q.b[p.d]=mask;q.d=depth+1;q.cost=p.cost+co;q.supportMask=p.supportMask|mask;
    sort(q.b.begin(),q.b.begin()+q.d);
    int rep[NV]={};for(int bi=0;bi<q.d;bi++)for(int vv=0;vv<NV;vv++)if(q.b[bi]>>vv&1)rep[vv]++;
    bool repok=true;for(int vv=0;vv<NV;vv++)if(rep[vv]>5)repok=false;
    if(!repok)continue;
    bool k6free=true;
    for(int a=0;a<q.d&&k6free;a++)for(int b=a+1;b<q.d&&k6free;b++)if(q.b[a]&q.b[b])
    for(int c=b+1;c<q.d&&k6free;c++)if((q.b[a]&q.b[c])&&(q.b[b]&q.b[c]))
    for(int d=c+1;d<q.d&&k6free;d++)if((q.b[a]&q.b[d])&&(q.b[b]&q.b[d])&&(q.b[c]&q.b[d]))
    for(int e=d+1;e<q.d&&k6free;e++)if((q.b[a]&q.b[e])&&(q.b[b]&q.b[e])&&(q.b[c]&q.b[e])&&(q.b[d]&q.b[e]))
    for(int f=e+1;f<q.d&&k6free;f++)if((q.b[a]&q.b[f])&&(q.b[b]&q.b[f])&&(q.b[c]&q.b[f])&&(q.b[d]&q.b[f])&&(q.b[e]&q.b[f]))k6free=false;
    if(!k6free)continue;
    if(!blocksConnected(q))continue;
    bool col=colorableK(q.b,q.d,K);
    ltrans++;
    if(!col){
     if(!terminal[q.d].find(q,lscans,liso))lmissing++;
     continue;
    }
    if(q.d==maxd)continue;
    int slack=23-q.cost;
    int rmax=maxd-q.d;
    if(slack/2<rmax)rmax=slack/2;
    if(rmax<1)continue;
    bool degok=true;
    for(int ii=0;ii<q.d&&degok;ii++){
     int dg=0;for(int jj=0;jj<q.d;jj++)if(ii!=jj&&(q.b[ii]&q.b[jj]))dg++;
     if(dg+rmax<5)degok=false;
    }
    if(!degok)continue;
    int horizonK=K-rmax;
    if(horizonK>=1&&horizonK<K&&colorableK(q.b,q.d,horizonK))continue;
    if(!parent[q.d].find(q,lscans,liso))lmissing++;
   }
  }
  double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  cerr<<"depth "<<depth<<" parents "<<par.reps.size()<<" transitions "<<ltrans<<" missing "<<lmissing<<" scans "<<lscans<<" iso "<<liso<<" time "<<sec<<"\n";
  alltrans+=ltrans;allmissing+=lmissing;allscans+=lscans;alliso+=liso;
 }
 cerr<<"TOTAL transitions "<<alltrans<<" missing "<<allmissing<<" scans "<<allscans<<" iso "<<alliso<<"\n";
 return (allmissing||badrows)?1:0;
}
