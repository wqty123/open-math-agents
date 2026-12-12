#include <bits/stdc++.h>
using namespace std;using u64=unsigned long long;
vector<pair<u64,u64>> rd(string p){ifstream in(p,ios::binary);vector<pair<u64,u64>> v;u64 a,b;while(in.read((char*)&a,8)){in.read((char*)&b,8);v.push_back({a,b});}sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());return v;}
int main(){auto a=rd("/tmp/cq.all.bin"),b=rd("/tmp/cs.all.bin");size_t i=0,j=0,both=0;while(i<a.size()&&j<b.size()){if(a[i]==b[j]){both++;i++;j++;}else if(a[i]<b[j])i++;else j++;}cout<<"distinct qs "<<a.size()<<" sicm "<<b.size()<<" intersection "<<both<<" qs_only "<<a.size()-both<<" sicm_only "<<b.size()-both<<"\n";}
