#include <bits/stdc++.h>
using namespace std;inline int pc(unsigned x){return __builtin_popcount(x);}int szcost(int s){return s==3?2:s==4?5:s==5?9:99;}
struct Rec{uint32_t p,t;uint16_t cand;uint8_t typ;uint64_t perm;};
int main(){
 int NS=7256376;vector<array<uint16_t,11>> rows(NS);vector<uint8_t> dep(NS);ifstream ri("/tmp/ss01_internal_rows.bin",ios::binary);for(int i=0;i<NS;i++){unsigned char h[23];ri.read((char*)h,23);dep[i]=h[0];memcpy(rows[i].data(),h+1,22);}
 ifstream bi("/tmp/scanbatch_k9pure_c145.bin",ios::binary);char magic[16];bi.read(magic,16);vector<uint32_t> ids(4096);vector<array<uint16_t,9>> pr(4096);for(int z=0;z<4096;z++){unsigned char h[28];bi.read((char*)h,28);memcpy(&ids[z],h,4);memcpy(pr[z].data(),h+4,18);}
 unordered_map<uint64_t,int> laneof;for(int i=0;i<4096;i++)laneof[((uint64_t)ids[i]<<16)|145]=i;vector<Rec> got(4096);vector<int> ngot(4096);
 ifstream fi("/tmp/sicm0001_edges.bin",ios::binary);vector<char> eb((istreambuf_iterator<char>(fi)),{});int ne=eb.size()/24;
 for(int i=0;i<ne;i++){unsigned char*q=(unsigned char*)eb.data()+24*i;uint32_t p,t;uint16_t cand;memcpy(&p,q,4);memcpy(&t,q+4,4);memcpy(&cand,q+8,2);if(cand!=145)continue;uint64_t key=((uint64_t)p<<16)|cand;auto it=laneof.find(key);if(it==laneof.end())continue;uint64_t perm;memcpy(&perm,q+16,8);if(q[10]==0)perm=0xcba9876543210ULL;got[it->second]={p,t,cand,q[10],perm};ngot[it->second]++;}
 int stats[3]={},acc=0,badtarget=0,badrec=0,missing=0;ofstream csv("/tmp/scanmem_lane251.csv");csv<<"lane,parent,target,perm4,perm5,pos,childrows\n";vector<uint32_t> cat;vector<uint64_t> perms;unordered_map<uint32_t,int> posof;unordered_map<uint64_t,int> pidx;
 int dbg=0;
 for(int z=0;z<4096;z++){
  auto r=pr[z];bool bad=false;for(int i=0;i<9;i++)if(pc((unsigned)(145&r[i]))>1)bad=true;int ic[9]={},inter[9]={};for(int i=0;i<9;i++)for(int j=0;j<9;j++)if(i!=j&&(r[i]&r[j]))ic[i]++;for(int i=0;i<9;i++)inter[i]=(r[i]&145)!=0;int cc=accumulate(inter,inter+9,0),mb=*max_element(ic,ic+9);bool hit=false;for(int i=0;i<9;i++)if(inter[i]&&ic[i]==mb)hit=true;bool pass=(cc>mb)||(cc==mb&&!hit);bool legal=!bad;int cl=!legal?0:pass?2:1;stats[cl]++;if(!(legal&&pass))continue;acc++;
  if(!ngot[z]){missing++;continue;}auto g=got[z];int mp[13];for(int x=0;x<13;x++)mp[x]=(g.perm>>(4*x))&15;vector<uint16_t> ch;for(int i=0;i<9;i++){int om=0,mm=r[i];while(mm){int x=__builtin_ctz((unsigned)mm);mm&=mm-1;om|=1<<mp[x];}ch.push_back(om);}int cm=0,mm=145;while(mm){int x=__builtin_ctz((unsigned)mm);mm&=mm-1;cm|=1<<mp[x];}ch.push_back(cm);sort(ch.begin(),ch.end());
  vector<uint16_t> want;for(int i=0;i<10;i++)want.push_back(rows[g.t][i]);sort(want.begin(),want.end());if(ch!=want){badtarget++;if(dbg++<3){cerr<<"bad lane "<<z<<" p "<<g.p<<" t "<<g.t<<" typ "<<(int)g.typ<<" ch";for(int x:ch)cerr<<" "<<x;cerr<<" want";for(int x:want)cerr<<" "<<x;cerr<<"\n";}}
  if(!posof.count(g.t)){posof[g.t]=cat.size();cat.push_back(g.t);}if(!pidx.count(g.perm)){pidx[g.perm]=perms.size();perms.push_back(g.perm);}
  uint64_t perm5=0;for(int x=0;x<13;x++)perm5|=(uint64_t)mp[x]<<(5*x);
  csv<<z<<","<<g.p<<","<<g.t<<","<<hex<<g.perm<<dec<<","<<hex<<perm5<<dec<<","<<posof[g.t]<<",";for(int i=0;i<10;i++){if(i)csv<<" ";csv<<want[i];}csv<<"\n";
 }
 cerr<<"stats ill rej acc "<<stats[0]<<","<<stats[1]<<","<<stats[2]<<" acccalc "<<acc<<" got "<<accumulate(ngot.begin(),ngot.end(),0)<<" missing "<<missing<<" badtarget "<<badtarget<<" uniquecat "<<cat.size()<<" uniqueperms "<<perms.size()<<"\n";
 ofstream po("/tmp/scanmem_cat.bin",ios::binary);uint32_t n=cat.size();po.write((char*)&n,4);for(uint32_t id:cat){po.write((char*)&id,4);po.write((char*)rows[id].data(),22);po.write("\0\0",2);}
 ofstream qo("/tmp/scanmem_perms.bin",ios::binary);uint32_t np=perms.size();qo.write((char*)&np,4);for(uint64_t x:perms)qo.write((char*)&x,8);
}
