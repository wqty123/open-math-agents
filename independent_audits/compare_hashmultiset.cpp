#include <bits/stdc++.h>
using namespace std;using u64=unsigned long long;
vector<pair<u64,u64>> rd(string p){ifstream in(p,ios::binary);vector<pair<u64,u64>> v;u64 a,b;while(in.read((char*)&a,8)){in.read((char*)&b,8);v.push_back({a,b});}sort(v.begin(),v.end());return v;}
int main(){auto a=rd("/tmp/cq.all.bin"),b=rd("/tmp/cs.all.bin");size_t same=0,first=0,da=0,db=0;for(size_t i=0;i<min(a.size(),b.size());i++){same+=a[i]==b[i];if(!first&&a[i]!=b[i])first=i+1;}for(size_t i=1;i<a.size();i++)da+=a[i]==a[i-1];for(size_t i=1;i<b.size();i++)db+=b[i]==b[i-1];cout<<"sizes "<<a.size()<<" "<<b.size()<<" sorted same "<<same<<" firstdiff "<<first<<" duplicatesAdjacent qs "<<da<<" sicm "<<db<<" distinct qs "<<a.size()-da<<" sicm "<<b.size()-db<<"\n";}
