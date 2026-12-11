#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;

struct Choice {
    uint8_t color, apex, x, y;
    bool loop;
    uint8_t w;
};
struct Row {
    int masks[11];
    int coreids[8];
    int ncore=0;
    int attids[6];
    int natt=0;
    int adj[11]={0};
    pair<int,int> pe[78];
    int npe=0;
};
struct Rng {
    uint64_t s;
    inline uint32_t next(){ s ^= s<<13; s ^= s>>7; s ^= s<<17; return (uint32_t)(s>>32); }
    inline int below(int n){ return next()%n; }
};

static inline void tripleVertices(int m,int out[3]){
    int k=0; for(int v=0;v<13;v++) if(m&(1<<v)) out[k++]=v;
}

bool chooseProperCore(const array<vector<Choice>,8>& ch,int ncore,const int conflict[8],int idx,int chosenColors[8],vector<Choice>& sel){
    if(idx==ncore) return true;
    for(const Choice& c: ch[idx]){
        bool ok=true;
        for(int j=0;j<idx;j++) if((conflict[idx]>>j)&1){
            if(chosenColors[j]==c.color){ok=false;break;}
        }
        if(ok){
            chosenColors[idx]=c.color;sel[idx]=c;
            if(chooseProperCore(ch,ncore,conflict,idx+1,chosenColors,sel)) return true;
        }
    }
    chosenColors[idx]=-1;
    return false;
}

// returns 0 no hit, otherwise trial count (1-based); negative codes for internal audit anomalies not expected
int testRow(const Row& R,uint64_t seed,int maxTrials,int* avoidFailPtr=nullptr){
    // decode static core geometry
    int cbits[8][3]; bool corepair[13][13]={};
    int corevertex[13]={};
    int supportList[13],nsup=0;
    for(int i=0;i<R.ncore;i++){
        tripleVertices(R.masks[R.coreids[i]],cbits[i]);
        for(int a=0;a<3;a++) corevertex[cbits[i][a]]=1;
        for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){
            int u=cbits[i][a],v=cbits[i][b];corepair[u][v]=corepair[v][u]=true;
        }
    }
    for(int v=0;v<13;v++) if(corevertex[v]) supportList[nsup++]=v;
    int conflict[8]={};
    for(int i=0;i<R.ncore;i++)for(int j=0;j<i;j++) if(R.masks[R.coreids[i]]&R.masks[R.coreids[j]]) conflict[i]|=1<<j;
    Rng rng{seed?seed:1};
    int avoidFail=0;
    for(int trial=1;trial<=maxTrials;trial++){
        int permLabels[13]={0,1,2,3,4,5,6,7,8,9,10,11,12};
        for(int i=12;i>0;i--){int j=rng.below(i+1);swap(permLabels[i],permLabels[j]);}
        int lab[13]; fill(lab,lab+13,-1);
        for(int i=0;i<nsup;i++) lab[supportList[i]]=permLabels[i];
        int inv[13]; fill(inv,inv+13,-1);
        for(int i=0;i<nsup;i++) inv[lab[supportList[i]]]=supportList[i];
        array<vector<Choice>,8> coreChoices;
        bool bad=false;
        for(int i=0;i<R.ncore;i++){
            int vv[3]={cbits[i][0],cbits[i][1],cbits[i][2]};
            for(int ai=0;ai<3;ai++){
                int z=vv[ai],x=vv[(ai+1)%3],y=vv[(ai+2)%3];
                int c=(lab[x]+lab[y])%13;
                int pc=(c-lab[z])%13; if(pc<0)pc+=13;
                if(pc==lab[z]) coreChoices[i].push_back({(uint8_t)c,(uint8_t)z,(uint8_t)x,(uint8_t)y,true,(uint8_t)z});
                else{
                    int w=inv[pc];
                    if(w>=0 && corepair[z][w]) coreChoices[i].push_back({(uint8_t)c,(uint8_t)z,(uint8_t)x,(uint8_t)y,false,(uint8_t)w});
                }
            }
            if(coreChoices[i].empty()){bad=true;break;}
        }
        if(bad) continue;
        vector<Choice> coreSel(R.ncore); int chosenColors[8]; fill(chosenColors,chosenColors+R.ncore,-1);
        if(!chooseProperCore(coreChoices,R.ncore,conflict,0,chosenColors,coreSel)) continue;
        // complete permutation labels for outside vertices
        int ppos=nsup;
        for(int v=0;v<13;v++) if(lab[v]<0) lab[v]=permLabels[ppos++];
        fill(inv,inv+13,-1); for(int v=0;v<13;v++) inv[lab[v]]=v;
        // attachment choices, exact core shielding only
        vector<Choice> attch[6]; int attcount[6]={};
        for(int ii=0;ii<R.natt;ii++){
            int bi=R.attids[ii];int vv[3];tripleVertices(R.masks[bi],vv);
            for(int ai=0;ai<3;ai++){
                int z=vv[ai],x=vv[(ai+1)%3],y=vv[(ai+2)%3];
                int c=(lab[x]+lab[y])%13;
                int pc=(c-lab[z])%13;if(pc<0)pc+=13;
                if(pc==lab[z]) attch[ii].push_back({(uint8_t)c,(uint8_t)z,(uint8_t)x,(uint8_t)y,true,(uint8_t)z});
                else{
                    int w=inv[pc];
                    if(w>=0 && corepair[z][w]) attch[ii].push_back({(uint8_t)c,(uint8_t)z,(uint8_t)x,(uint8_t)y,false,(uint8_t)w});
                }
            }
            if(attch[ii].empty()){bad=true;break;}
        }
        if(bad) continue;
        // enumerate attachment combinations. natt<=6 and choices<=3.
        int total=1; for(int ii=0;ii<R.natt;ii++) total*=max(1,(int)attch[ii].size());
        int fixed[11]; fill(fixed,fixed+11,-1);
        for(int i=0;i<R.ncore;i++) fixed[R.coreids[i]]=coreSel[i].color;
        bool hit=false;
        for(int code=0;code<total && !hit;code++){
            int q=code;
            for(int ii=0;ii<R.natt;ii++){
                int sz=attch[ii].size();int k=q%sz;q/=sz;
                fixed[R.attids[ii]]=attch[ii][k].color;
            }
            bool ok=true;
            for(int i=0;i<11 && ok;i++)for(int j=i+1;j<11;j++) if((R.adj[i]>>j)&1){
                if(fixed[i]==fixed[j]){ok=false;break;}
            }
            if(!ok) continue;
            // independent avoidance audit; mathematically redundant if anchors are correct
            bool avoid=true;
            for(int i=0;i<11 && avoid;i++){
                int bm=R.masks[i],c=fixed[i];
                for(int ei=0;ei<R.npe;ei++){
                    int u=R.pe[ei].first,v=R.pe[ei].second;
                    if((bm&((1<<u)|(1<<v))) && ((lab[u]+lab[v])%13)==c){avoid=false;break;}
                }
            }
            if(!avoid){avoidFail++;continue;}
            hit=true;
        }
        if(hit){if(avoidFailPtr)*avoidFailPtr=avoidFail;return trial;}
    }
    if(avoidFailPtr)*avoidFailPtr=avoidFail;
    return 0;
}

int main(int argc,char**argv){
    string ref="/tmp/d11ref/d11s13_reference_pkg";
    int maxRows=argc>1?atoi(argv[1]):2147483647;
    int maxTrials=argc>2?atoi(argv[2]):10000;
    vector<string> lines;
    ifstream fin(ref+"/biglines_K5_d11.txt");
    string line;
    while(getline(fin,line)){
        istringstream ss(line);int d;string sup;if(!(ss>>d>>sup))continue;
        if(sup=="1fff") lines.push_back(line);
    }
    int nlines=lines.size();
    vector<uint16_t> coremasks(nlines);{
        ifstream cf(ref+"/d11s13_k5core_meta.bin.core",ios::binary);
        cf.read((char*)coremasks.data(),2*nlines);
    }
    vector<uint8_t> hyper(nlines);{
        ifstream hf(ref+"/d11s13_k4hypertype_map.bin",ios::binary);
        hf.read((char*)hyper.data(),nlines);
    }
    vector<int> rowids;
    for(int z=0;z<nlines;z++) if(hyper[z]>=1 && hyper[z]<=12) rowids.push_back(z);
    if((int)rowids.size()>maxRows) rowids.resize(maxRows);
    int n=rowids.size();
    vector<int> result(n),trials(n),avoid(n),hyps(n),rowsout(n);
    vector<long long> coreHits(n,0);
    cerr<<"rows "<<n<<"\n";
    #pragma omp parallel for schedule(dynamic,32)
    for(int ri=0;ri<n;ri++){
        int z=rowids[ri];Row R;
        istringstream ss(lines[z]);int d;string sup;ss>>d>>sup;
        for(int i=0;i<11;i++)ss>>R.masks[i];
        int cm=coremasks[z];
        for(int i=0;i<11;i++){
            if((cm>>i)&1)R.coreids[R.ncore++]=i;
        }
        for(int i=0;i<11;i++) if(!((cm>>i)&1)) R.attids[R.natt++]=i;
        for(int i=0;i<11;i++)for(int j=i+1;j<11;j++) if(R.masks[i]&R.masks[j]){R.adj[i]|=1<<j;R.adj[j]|=1<<i;}
        bool covered[13][13]={};
        for(int i=0;i<11;i++){
            int vv[3];tripleVertices(R.masks[i],vv);
            for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)covered[vv[a]][vv[b]]=covered[vv[b]][vv[a]]=true;
        }
        for(int v=0;v<13;v++)for(int u=0;u<v;u++)if(!covered[u][v])R.pe[R.npe++]={u,v};
        int av=0;
        uint64_t seed=0x9e3779b97f4a7c15ull ^ ((uint64_t)z*0xbf58476d1ce4e5b9ull) ^ ((uint64_t)ri<<32);
        int ans=testRow(R,seed,maxTrials,&av);
        result[ri]=ans?1:0;trials[ri]=ans;avoid[ri]=av;hyps[ri]=hyper[z];rowsout[ri]=z;
    }
    int hits=0,avoidsum=0; long long sumtr=0;int maxtr=0;map<int,array<int,4>> by;
    for(int i=0;i<n;i++){
        hits+=result[i];avoidsum+=avoid[i];sumtr+=trials[i];maxtr=max(maxtr,trials[i]);
        auto &a=by[hyps[i]];a[0]++;a[1]+=result[i];a[2]+=trials[i];a[3]=max(a[3],trials[i]);
    }
    cout<<"total "<<hits<<"/"<<n<<" avoidsum "<<avoidsum<<" meantrials "<<(double)sumtr/max(1,hits)<<" maxtrials "<<maxtr<<"\n";
    for(auto &[h,a]:by)cout<<"hyper "<<h<<" hit "<<a[1]<<"/"<<a[0]<<" meantr "<<(a[1]?(double)a[2]/a[1]:0)<<" maxtr "<<a[3]<<"\n";
    ofstream jo("/tmp/coreshield_validation_results.jsonl");
    for(int i=0;i<n;i++)jo<<"{\"row\":"<<rowsout[i]<<",\"hypertype\":"<<hyps[i]<<",\"hit\":"<<result[i]<<",\"trials\":"<<trials[i]<<",\"avoidfail\":"<<avoid[i]<<"}\n";
    return hits==n?0:2;
}
