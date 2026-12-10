#include <bits/stdc++.h>
using namespace std;using u128=__uint128_t;
int main(){
 vector<pair<int,int>> ep; vector<int> ei(169,-1);
 for(int j=0;j<13;j++)for(int i=0;i<j;i++){ei[i*13+j]=ep.size();ep.push_back({i,j});}
 u128 FF[13]={0};
 for(int r=0;r<13;r++)for(int z=1;z<=6;z++){int a=(r+z)%13,b=(r+13-z)%13;if(a>b)swap(a,b);FF[r]|=((u128)1)<<ei[a*13+b];}
 string line;long rows=0,solved=0;double avgp=0;int maxp=0;
 while(getline(cin,line)){
  rows++;stringstream ss(line);int m;string suph;ss>>m>>suph;vector<int> ms(m);for(auto &x:ms)ss>>x;string bar;ss>>bar;vector<int> lc(m);for(auto &x:lc)ss>>x;
  u128 cov=0;for(int x:ms){vector<int> vs;for(int v=0;v<13;v++)if((x>>v)&1)vs.push_back(v);for(int a=0;a<(int)vs.size();a++)for(int b=a+1;b<(int)vs.size();b++)cov|=((u128)1)<<ei[vs[a]*13+vs[b]];}
  u128 uncov=~cov;u128 avoid[5];unsigned long long lowdegPacked[5][5];
  for(int c=0;c<5;c++){
   int sup=0;for(int z=0;z<m;z++)if(lc[z]==c)sup|=ms[z];
   u128 av=0;for(int e=0;e<78;e++){auto [i,j]=ep[e];if(!((sup>>i)&1)&&!((sup>>j)&1))av|=((u128)1)<<e;}avoid[c]=av;
   for(int f=0;f<5;f++){
    u128 sel=uncov&av&FF[f];unsigned long long pk=0;
    for(int v=0;v<13;v++){int cnt=0;for(int e=0;e<78;e++)if(((sel>>e)&1)&&(ep[e].first==v||ep[e].second==v))cnt++;pk|=(unsigned long long)cnt<<(4*v);}
    lowdegPacked[c][f]=pk;
   }
  }
  unsigned long long pdp=0;for(int v=0;v<13;v++){int cnt=0;for(int e=0;e<78;e++)if(((uncov>>e)&1)&&(ep[e].first==v||ep[e].second==v))cnt++;pdp|=(unsigned long long)cnt<<(4*v);}
  int perm[5]={0,1,2,3,4},pc=0;bool good=false;
  do{
   pc++;unsigned long long lp=0;
   // factor perm[c] assigned to color c
   for(int c=0;c<5;c++)lp+=lowdegPacked[c][perm[c]];
   bool ok=true;int crit=0;
   for(int v=0;v<13;v++){int p=(pdp>>(4*v))&15,l=(lp>>(4*v))&15,r=p-l;if(r<0||r>8){ok=false;break;}if(r==8)crit|=1<<v;}
   if(ok){
    int cn=__builtin_popcount(crit);
    if(cn<=2)good=true;
    else if(cn==3){
     int vs[3],q=0;for(int v=0;v<13;v++)if((crit>>v)&1)vs[q++]=v;
     auto isedge=[&](int x,int y){if(x>y)swap(x,y);return ((uncov>>ei[x*13+y])&1);};
     int ec=isedge(vs[0],vs[1])+isedge(vs[0],vs[2])+isedge(vs[1],vs[2]);if(ec<=2)good=true;
    }
   }
   if(good){avgp+=pc;maxp=max(maxp,pc);break;}
  }while(next_permutation(perm,perm+5));
  if(good){solved++;cout<<rows-1;for(int z=0;z<m;z++)cout<<" "<<perm[lc[z]];cout<<"\n";}
 }
 cerr<<"fixed01234 anyperm rows "<<rows<<" solved "<<solved<<" fail "<<rows-solved<<" avgtry "<<avgp/max(1L,solved)<<" maxtry "<<maxp<<"\n";
}
