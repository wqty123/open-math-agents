#include <bits/stdc++.h>
#include <omp.h>
#define set nauty_set
#include <nauty/nauty.h>
#undef MAXN
using namespace std;

static const int NV=13;
static const int MAXD=11;
static const int MAXNN=NV+MAXD;

struct CanonEnv {
  graph g[MAXNN], cg[MAXNN];
  int lab[MAXNN], ptn[MAXNN], orbits[MAXNN];
  DEFAULTOPTIONS_GRAPH(options);
  statsblk stats;
  CanonEnv(){ options.getcanon=TRUE; options.defaultptn=FALSE; }
};

static string canon_key(const array<int,MAXD>& blocks, int d, CanonEnv& env){
  int n=NV+d, m=SETWORDSNEEDED(n);
  EMPTYGRAPH(env.g,m,n);
  for(int bi=0;bi<d;bi++){
    int bn=NV+bi;
    for(int v=0;v<NV;v++) if((blocks[bi]>>v)&1) ADDONEEDGE(env.g,bn,v,m);
  }
  for(int i=0;i<n;i++){env.lab[i]=i; env.ptn[i]=1;}
  env.ptn[NV-1]=0; env.ptn[n-1]=0;
  densenauty(env.g,env.lab,env.ptn,env.orbits,&env.options,&env.stats,m,n,env.cg);
  string key; key.reserve((n*(n-1)/2+7)/8);
  unsigned char cur=0; int bits=0;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
    int adjbit=ISELEMENT(env.cg+i*m,j)?1:0;
    cur=(unsigned char)((cur<<1)|adjbit); bits++;
    if(bits==8){key.push_back((char)cur);cur=0;bits=0;}
  }
  if(bits){cur=(unsigned char)(cur<<(8-bits));key.push_back((char)cur);}
  return key;
}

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
    for(int c=0;c<K;c++)if(!((forbidden>>c)&1)){
      color[v]=c;colored++;
      if(bt())return true;
      colored--;color[v]=-1;
    }
    return false;
  };
  return bt();
}

struct Config{
  array<int,MAXD> b{};
  int d=0,cost=0,supportMask=0;
};

static inline int costof(int s){return s==3?2:s==4?5:9;}
static inline bitset<256> pairbits(int mask){
  bitset<256> pb;
  for(int a=0;a<NV;a++)if((mask>>a)&1)for(int b=a+1;b<NV;b++)if((mask>>b)&1)pb[a*NV+b]=1;
  return pb;
}

int main(int argc,char**argv){
  int K=argc>1?atoi(argv[1]):5;
  int maxd=argc>2?atoi(argv[2]):MAXD;
  int nth=argc>3?atoi(argv[3]):8;
  omp_set_num_threads(nth);
  vector<CanonEnv> envs(nth);
  vector<int> subsets;vector<int> ssz;
  for(int s=3;s<=5;s++){
    vector<int> cur;
    function<void(int)> rec=[&](int start){
      if((int)cur.size()==s){
        int mask=0;for(int v:cur)mask|=1<<v;
        subsets.push_back(mask);ssz.push_back(s);return;
      }
      for(int x=start;x<NV;x++){cur.push_back(x);rec(x+1);cur.pop_back();}
    };
    rec(0);
  }
  cerr<<"subsets "<<subsets.size()<<" threads "<<nth<<"\n";
  vector<bitset<256>> subsetpairs(subsets.size());
  for(size_t i=0;i<subsets.size();i++)subsetpairs[i]=pairbits(subsets[i]);
  vector<Config> curv(1);
  auto t0=chrono::steady_clock::now();
  for(int depth=1;depth<=maxd;depth++){
    vector<unordered_map<string,int>> locseen(nth);
    vector<vector<Config>> loccfg(nth);
    vector<long long> vgen(nth),vvalid(nth),vchrom(nth),vdup(nth);
    #pragma omp parallel for schedule(dynamic,16)
    for(int pi=0;pi<(int)curv.size();pi++){
      int tid=omp_get_thread_num();
      CanonEnv &env=envs[tid];
      const Config &p=curv[pi];
      bitset<256> usedp;
      for(int i=0;i<p.d;i++)usedp|=pairbits(p.b[i]);
      int maxsupport=__builtin_popcount((unsigned)p.supportMask)+(maxd-depth+1)*5;
      if(maxsupport<12)continue;
      for(size_t si=0;si<subsets.size();si++){
        int mask=subsets[si],sz=ssz[si],co=costof(sz);
        if(p.cost+co>23)continue;
        if((subsetpairs[si]&usedp).any())continue;
        Config q=p;
        q.b[p.d]=mask;q.d=depth;q.cost=p.cost+co;q.supportMask=p.supportMask|mask;
        vgen[tid]++;
        if(!colorableK(q.b,depth,K)){vchrom[tid]++;continue;}
        vvalid[tid]++;
        string key=canon_key(q.b,depth,env);
        auto ins=locseen[tid].emplace(key,(int)loccfg[tid].size());
        if(ins.second)loccfg[tid].push_back(q);else vdup[tid]++;
      }
    }
    unordered_map<string,int> seen;
    vector<Config> nxt;
    long long generated=0,valid=0,chrompruned=0,dup=0;
    for(int t=0;t<nth;t++){
      generated+=vgen[t];valid+=vvalid[t];chrompruned+=vchrom[t];dup+=vdup[t];
      for(auto &kv:locseen[t]){
        auto ins=seen.emplace(kv.first,(int)nxt.size());
        if(ins.second)nxt.push_back(loccfg[t][kv.second]);else dup++;
      }
      locseen[t].clear();loccfg[t].clear();loccfg[t].shrink_to_fit();
    }
    double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    cerr<<"K"<<K<<" depth "<<depth<<" parents "<<curv.size()<<" generated "<<generated<<" valid "<<valid<<" chrompruned "<<chrompruned<<" dup "<<dup<<" canon "<<nxt.size()<<" time "<<sec<<"\n";
    if(depth>=6){
      vector<long long> counts(nth*2,0);
      vector<vector<string>> lines(nth);
      #pragma omp parallel for schedule(dynamic,128)
      for(int qi=0;qi<(int)nxt.size();qi++){
        int tid=omp_get_thread_num();
        auto &q=nxt[qi];
        int sup=__builtin_popcount((unsigned)q.supportMask);
        if(sup<12||q.cost>23)continue;
        counts[tid*2]++;
        if(!colorableK(q.b,depth,K-1)){
          counts[tid*2+1]++;
          ostringstream os;
          os<<depth<<" "<<hex<<q.supportMask<<dec;
          for(int i=0;i<depth;i++)os<<" "<<q.b[i];
          lines[tid].push_back(os.str());
        }
      }
      long long basic=0,exact=0;
      string outname=string("/home/ubuntu/biglines_K")+to_string(K)+"_d"+to_string(depth)+".txt";
      ofstream out(outname);
      for(int t=0;t<nth;t++){
        basic+=counts[t*2];exact+=counts[t*2+1];
        for(auto &x:lines[t])out<<x<<"\n";
      }
      cerr<<"depth "<<depth<<" terminal basic "<<basic<<" exact-chromatic-"<<K<<" candidates "<<exact<<" written "<<outname<<"\n";
    }
    curv.swap(nxt);
    if(curv.empty())break;
  }
}
