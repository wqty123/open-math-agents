#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream tf("/tmp/target_rows_sicm0001.bin",ios::binary);tf.seekg(0,ios::end);size_t ts=tf.tellg();tf.seekg(0);vector<char> td(ts);tf.read(td.data(),ts);
 unordered_set<uint32_t> targ;targ.reserve(8000000);size_t pos=0;uint32_t nr=0;
 while(pos<ts){uint32_t child,tno;uint8_t k,z;memcpy(&child,td.data()+pos,4);memcpy(&tno,td.data()+pos+4,4);k=td[pos+8];pos+=10+2*k;targ.insert(child);nr++;}
 ifstream ef("/tmp/sicm0001_edges.bin",ios::binary);ef.seekg(0,ios::end);size_t es=ef.tellg();ef.seekg(0);vector<char> ed(es);ef.read(ed.data(),es);
 size_t m=es/24,rem=es%24;unordered_map<uint32_t,uint32_t> defparent;defparent.reserve(8000000);
 uint64_t targetDef=0,targetRef=0,ref1=0,ref2=0,multi=0,other=0;unordered_map<uint32_t,uint32_t> refcnt;refcnt.reserve(8000000);
 for(size_t z=0;z<m;z++){auto p=ed.data()+24*z;uint32_t pid,cid;memcpy(&pid,p,4);memcpy(&cid,p+4,4);uint8_t fl=p[10];if(!targ.count(cid))continue;if(fl==0){targetDef++;auto r=defparent.emplace(cid,pid);if(!r.second)multi++;}else if(fl==1||fl==2){targetRef++;refcnt[cid]++;if(fl==1)ref1++;else ref2++;}else other++;}
 unordered_map<uint32_t,long long> cnt;cnt.reserve(2000000);for(auto [c,p]:defparent)cnt[p]++;
 vector<long long> vs;for(auto&x:cnt)vs.push_back(x.second);sort(vs.begin(),vs.end());
 cout<<"target rows "<<nr<<" edgeRecords "<<m<<" rem "<<rem<<" targetDef "<<targetDef<<" targetRef "<<targetRef<<" multiDef "<<multi<<" other "<<other<<" definitional parents "<<vs.size()<<" refType1 "<<ref1<<" refType2 "<<ref2<<"\n";
 uint64_t rowsWithRef=refcnt.size(),maxref=0;for(auto&x:refcnt)maxref=max<uint64_t>(maxref,x.second);cout<<"target rows with refs "<<rowsWithRef<<" without refs "<<(uint64_t)nr-rowsWithRef<<" max refs per row "<<maxref<<"\n";
 if(!vs.empty()){
 cout<<"bucket size min "<<vs.front()<<" p50 "<<vs[vs.size()/2]<<" p90 "<<vs[vs.size()*9/10]<<" p99 "<<vs[vs.size()*99/100]<<" max "<<vs.back()<<"\n";
 long long over8192=0,over4096=0,over2048=0,over1024=0;for(long long x:vs){over8192+=x>8192;over4096+=x>4096;over2048+=x>2048;over1024+=x>1024;}
 cout<<"over1024 "<<over1024<<" over2048 "<<over2048<<" over4096 "<<over4096<<" over8192 "<<over8192<<"\n";
 cout<<"top";for(int i=0;i<30&&i<(int)vs.size();i++)cout<<" "<<vs[vs.size()-1-i];cout<<"\n";
 }
}
