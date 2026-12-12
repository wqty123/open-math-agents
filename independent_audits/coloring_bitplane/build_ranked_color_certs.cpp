#include <bits/stdc++.h>
using namespace std;
int main(){
 ifstream ci("/tmp/d13mp002_sicm_cyclic.bin",ios::binary);vector<char> cb((istreambuf_iterator<char>(ci)),{});uint32_t rowsn,np;memcpy(&rowsn,cb.data()+8,4);memcpy(&np,cb.data()+12,4);vector<uint64_t> ws(np);for(uint32_t i=0;i<np;i++)memcpy(&ws[i],cb.data()+16+8*i,8);
 ifstream tf("/tmp/target_rows_sicm0001.bin",ios::binary);tf.seekg(0,ios::end);size_t ts=tf.tellg();tf.seekg(0);vector<char> td(ts);tf.read(td.data(),ts);
 vector<array<uint16_t,11>> rows;vector<uint8_t> ks;rows.reserve(7200000);ks.reserve(7200000);size_t pos=0;
 while(pos<ts){uint32_t child,tno;uint8_t k,z;memcpy(&child,td.data()+pos,4);memcpy(&tno,td.data()+pos+4,4);k=td[pos+8];z=td[pos+9];pos+=10;array<uint16_t,11> ms{};memcpy(ms.data(),td.data()+pos,2*k);pos+=2*k;rows.push_back(ms);ks.push_back(k);}
 ifstream fi("/tmp/target_cyclic_certificates.bin",ios::binary);vector<char> cd((istreambuf_iterator<char>(fi)),{});if(cd.size()!=rows.size()*10ull){cerr<<"bad input cert size\n";return 2;}
 vector<uint32_t> freq(np);for(size_t z=0;z<rows.size();z++){uint16_t pi;memcpy(&pi,cd.data()+10*z,2);if(pi<np)freq[pi]++;}
 vector<int> order;for(int i=0;i<(int)np;i++)if(freq[i])order.push_back(i);sort(order.begin(),order.end(),[&](int a,int b){if(freq[a]!=freq[b])return freq[a]>freq[b];return a<b;});
 vector<uint16_t> remap(np,65535);for(int i=0;i<(int)order.size();i++)remap[order[i]]=i;
 cerr<<"used perms "<<order.size()<<"\n";
 // binary catalog: 8 bytes per perm, 13 nibbles.
 ofstream cat("/tmp/ranked_cyclic_perms_u64.bin",ios::binary);ofstream cathex("/tmp/ranked_cyclic_perms_hex.txt");ofstream provenance("/tmp/ranked_cyclic_perm_original_indices.bin",ios::binary);
 for(int opi:order){uint64_t w=ws[opi],q=0;for(int x=0;x<13;x++)q|=(uint64_t)((w>>(5*x))&31)<<(4*x);cat.write((char*)&q,8);cathex<<hex<<setw(13)<<setfill('0')<<q<<"\n";uint16_t o=opi;provenance.write((char*)&o,2);}
 ofstream out("/tmp/target_color_certificates_ranked_u64.bin",ios::binary);
 array<int,64> rankhist{};uint64_t maxcert=0;
 for(size_t z=0;z<rows.size();z++){
  uint16_t pi;uint64_t packed;memcpy(&pi,cd.data()+10*z,2);memcpy(&packed,cd.data()+10*z+2,8);
  uint16_t rp=pi<np?remap[pi]:65535;if(rp==65535){cerr<<"missing rank at row "<<z<<"\n";return 3;}
  int k=ks[z];uint64_t cert=rp;
  for(int i=0;i<k;i++){uint64_t c=(packed>>(5*i))&31;if(c>=16){cerr<<"color overflow\n";return 4;}cert|=c<<(9+4*i);}
  out.write((char*)&cert,8);maxcert=max(maxcert,cert);if(rp<64)rankhist[rp]++;
 }
 cerr<<"wrote ranked certs; top ranks";for(int i=0;i<10;i++)cerr<<" "<<i<<":"<<rankhist[i];cerr<<" maxcert "<<hex<<maxcert<<dec<<"\n";
 cout<<"RANKED rows "<<rows.size()<<" perms "<<order.size()<<" maxcertbits "<<(64-__builtin_clzll(maxcert))<<"\n";
 return 0;
}
