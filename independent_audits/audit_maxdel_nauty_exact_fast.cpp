#include <bits/stdc++.h>
using namespace std;
#define set nauty_set
#include "nauty.h"
struct Key{uint64_t w[24];uint8_t k;bool operator==(Key const&o)const{return k==o.k&&!memcmp(w,o.w,sizeof(w));}bool operator<(Key const&o)const{if(k!=o.k)return k<o.k;return memcmp(w,o.w,sizeof(w))<0;}};
struct Inc{uint32_t child,parent;uint16_t line;bool operator<(Inc const&o)const{return child<o.child||(child==o.child&&(parent<o.parent||(parent==o.parent&&line<o.line)));}bool operator==(Inc const&o)const{return child==o.child&&parent==o.parent&&line==o.line;}};
static inline uint16_t applyperm(uint64_t p,uint16_t m){uint16_t r=0;for(int v=0;v<13;v++)if((m>>v)&1){int to=(p>>(4*v))&15;r|=1<<to;}return r;}
static inline void build_graph(const uint16_t*ms,int k,graph*g,int m){int n=13+k;EMPTYGRAPH(g,m,n);for(int b=0;b<k;b++)for(int x=0;x<13;x++)if((ms[b]>>x)&1)ADDONEEDGE(g,x,13+b,m);}
static inline Key graph_key(const graph*g,int k){Key key{};memcpy(key.w,g,(13+k)*sizeof(graph));key.k=k;return key;}
static inline Key canon_key(const uint16_t*ms,int k){int n=13+k,m=1;graph g[24],cg[24];int lab[24],ptn[24],orbits[24];DEFAULTOPTIONS_GRAPH(options);statsblk stats;options.getcanon=TRUE;options.defaultptn=FALSE;build_graph(ms,k,g,m);for(int i=0;i<n;i++){lab[i]=i;ptn[i]=1;}ptn[12]=ptn[n-1]=0;memset(cg,0,sizeof(cg));densenauty(g,lab,ptn,orbits,&options,&stats,m,n,cg);return graph_key(cg,k);}
int main(){
 const int NS=7256376;
 ifstream ef("/tmp/sicm0001_edges.bin",ios::binary);vector<unsigned char>e((istreambuf_iterator<char>(ef)),{});size_t ne=e.size()/24;
 vector<uint32_t> par(NS,0);vector<uint16_t> defcand(NS,0);
 for(size_t z=0;z<ne;z++){auto p=e.data()+z*24;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);uint16_t ca;memcpy(&ca,p+8,2);if(p[10]==0){par[cid]=pid;defcand[cid]=ca;}}
 vector<array<uint16_t,11>> rows(NS);vector<uint8_t> kk(NS,0);rows[0].fill(0);
 for(int cid=1;cid<NS;cid++){int p=par[cid];rows[cid].fill(0);kk[cid]=kk[p]+1;for(int i=0;i<kk[p];i++)rows[cid][i]=rows[p][i];rows[cid][kk[p]]=defcand[cid];sort(rows[cid].begin(),rows[cid].begin()+kk[cid]);}
 vector<char> istarget(NS,0);size_t tr=0;
 ifstream f("/tmp/target_rows_sicm0001.bin",ios::binary);
 while(1){uint32_t gi,ord;unsigned char k0,res;f.read((char*)&gi,4);f.read((char*)&ord,4);f.read((char*)&k0,1);f.read((char*)&res,1);if(!f)break;int K=k0;uint16_t ms[11];f.read((char*)ms,2*K);if(gi<NS){istarget[gi]=1;tr++;}}
 vector<Inc> incs;incs.reserve(11000000);
 for(size_t z=0;z<ne;z++){auto p=e.data()+z*24;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);uint16_t ca;memcpy(&ca,p+8,2);uint64_t perm;memcpy(&perm,p+16,8);if(cid<NS&&istarget[cid])incs.push_back({cid,pid,uint16_t(p[10]==0?ca:applyperm(perm,ca))});}
 sort(incs.begin(),incs.end());incs.erase(unique(incs.begin(),incs.end()),incs.end());
 cerr<<"target "<<tr<<" unique incoming child/parent/line "<<incs.size()<<"\n";
 size_t pos=0,rowct=0,lineExact=0,orbitExact=0,bad=0,mismatchRows=0,missing=0,extra=0;double meanMax=0;
 unordered_map<uint32_t,Key> pcache;pcache.reserve(1000000);
 f.clear();f.seekg(0);
 while(1){
  uint32_t gi,ord;unsigned char k0,res;f.read((char*)&gi,4);f.read((char*)&ord,4);f.read((char*)&k0,1);f.read((char*)&res,1);if(!f)break;int K=k0;uint16_t arr[11];f.read((char*)arr,2*K);rowct++;
  int mxsz=0,sz[11],ic[11]={};for(int i=0;i<K;i++){sz[i]=__builtin_popcount(arr[i]);mxsz=max(mxsz,sz[i]);}
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(i!=j&&(arr[i]&arr[j]))ic[i]++;
  int best=-1;for(int i=0;i<K;i++)if(sz[i]==mxsz)best=max(best,ic[i]);
  vector<uint16_t> mx;for(int i=0;i<K;i++)if(sz[i]==mxsz&&ic[i]==best)mx.push_back(arr[i]);sort(mx.begin(),mx.end());meanMax+=mx.size();
  vector<uint16_t> lines;vector<uint32_t> parents;
  while(pos<incs.size()&&incs[pos].child==gi){lines.push_back(incs[pos].line);parents.push_back(incs[pos].parent);pos++;}
  sort(lines.begin(),lines.end());lines.erase(unique(lines.begin(),lines.end()),lines.end());
  sort(parents.begin(),parents.end());parents.erase(unique(parents.begin(),parents.end()),parents.end());
  if(lines==mx){lineExact++;continue;}
  mismatchRows++;
  vector<Key> want;
  for(int i=0;i<K;i++)if(sz[i]==mxsz&&ic[i]==best){uint16_t pm[11];int nk=0;for(int j=0;j<K;j++)if(j!=i)pm[nk++]=arr[j];Key key=canon_key(pm,nk);if(find(want.begin(),want.end(),key)==want.end())want.push_back(key);}
  sort(want.begin(),want.end());
  vector<Key> got;
  for(auto pp:parents){auto it=pcache.find(pp);if(it==pcache.end())it=pcache.emplace(pp,canon_key(rows[pp].data(),kk[pp])).first;Key key=it->second;if(find(got.begin(),got.end(),key)==got.end())got.push_back(key);}
  sort(got.begin(),got.end());
  if(want==got)orbitExact++;
  else{bad++;bool miss=false,ext=false;for(auto&k:want)if(find(got.begin(),got.end(),k)==got.end())miss=true;for(auto&k:got)if(find(want.begin(),want.end(),k)==want.end())ext=true;missing+=miss;extra+=ext;if(bad<=5)cerr<<"bad gi"<<gi<<" want"<<want.size()<<" got"<<got.size()<<" miss"<<miss<<" extra"<<ext<<"\n";}
 }
 cerr<<"rows "<<rowct<<" lineExact "<<lineExact<<" orbitExact "<<orbitExact<<" exactTotal "<<lineExact+orbitExact<<" mismatchRows "<<mismatchRows<<" bad "<<bad<<" missing "<<missing<<" extra "<<extra<<" meanMaxLines "<<meanMax/rowct<<"\n";
}
