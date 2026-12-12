#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

constexpr int prime=1009;
int inv[prime];
constexpr int FMAX=14,NMAX=18,VMAX=11;
struct Row {
    int med, sign, mask;
    int partner[NMAX];
    int eq[6][VMAX];
};
bool precedes(const Row& u,const Row& v) {
    if(!u.sign||!v.sign||u.med>=v.med)return false;
    int shared=u.mask & v.mask;
    while(shared) {
        int i=__builtin_ctz(shared);
        if(u.partner[i]>=v.partner[i])return false;
        shared &= shared-1;
    }
    return true;
}
bool fullRank(int g,int dim,const Row& a,const Row& b,const Row& c) {
    int piv[VMAX][VMAX]={}, n=0;
    for(auto row:{&a,&b,&c})for(int h=0;h<g;h++) {
        int v[VMAX];
        for(int j=0;j<dim;j++)v[j]=(prime+row->eq[h][j])%prime;
        for(int j=0;j<dim;j++)if(v[j]) {
            const int k=v[j];
            if(piv[j][j]) {
                for(int i=j+1;i<dim;i++)
                    v[i]=(v[i]+(prime-k)*piv[j][i])%prime;
            } else {
                if(++n==dim)return true;
                for(int i=j;i<dim;i++)piv[j][i]=(inv[k]*v[i])%prime;
                break;
            }
        }
    }
    return false;
}
void sweep(int b,ofstream& out){
    int f=b+5,n=f+4,g=(b+3)/2,dim=f/2+4;
    assert((b==7 || b==9) && f<=FMAX && n<=NMAX && dim<=VMAX);
    vector<int> coreMasks;
    vector<Row> rows(1<<f);
    for(int m=1;m<(1<<f);m++)if(__builtin_popcount(m)==5){
        coreMasks.push_back(m);
    }
    long long positions=0, validrows=0,pairs=0,candidates=0,full=0;
    // O is the exterior mask on A. Rank zero must be core.
    for(int O=0;O<(1<<n);O+=2)if(__builtin_popcount(O)==4) {
        positions++;
        int sigma[NMAX], col[NMAX], core[FMAX], cf=0,co=0;
        for(int x=0;x<n;x++) {
            if(O>>x & 1) {
                sigma[x]=1;
                col[x]=f/2+co++;
            } else {
                core[cf]=x;
                col[x]=min(cf,f-1-cf);
                sigma[x]=cf<f/2?1:-1;
                cf++;
            }
        }
        assert(co==4 && cf==f);
        vector<int> enabled;
        // m indexes the five omitted core points, in increasing core rank.
        for(int m:coreMasks) {
            auto &w=rows[m];
            w.sign=0;
            int E=(1<<n)-1;
            for(int rest=m;rest;rest&=rest-1)E^=1<<core[__builtin_ctz(rest)];
            int index[NMAX],count=0;
            for(int rest=E;rest;rest&=rest-1)index[count++]=__builtin_ctz(rest);
            assert(count==2*g+1);
            w.med=index[g];
            w.mask=E;
            for(int j=0;j<count;j++)w.partner[index[j]]=index[count-1-j];
            int lo=0,hi=0;
            for(int j=0;j<f;j++)if(!(m>>j & 1)) {
                int x=w.partner[core[j]],y=core[f-1-j];
                lo+=(x<y); hi+=(x>y);
            }
            if(hi==b)w.sign=1;
            if(lo==b && !(m&1))w.sign=-1;
            if(!w.sign)continue;
            validrows++;
            // Positive later rows omit rank zero.
            if(m&1)enabled.push_back(m);
            for(int j=0;j<g;j++){
                auto &v=w.eq[j];
                fill(v,v+VMAX,0);
                for(int x:{index[j],index[count-1-j]})v[col[x]]+=sigma[x];
                v[col[w.med]]-=2*sigma[w.med];
            }
        }
        for(int v:enabled)for(int w:enabled)if((v&w)==1 && precedes(rows[v],rows[w])) {
            pairs++;
            int left=((1<<f)-1)^(v|w);
            auto take=[&](int u) {
                if(!precedes(rows[u],rows[v])||!precedes(rows[u],rows[w]))return;
                candidates++;
                if(fullRank(g,dim,rows[u],rows[v],rows[w]))full++;
                else out<<b<<" "<<O<<" "<<u<<" "<<v<<" "<<w<<"\n";
            };
            // For b=7, each of the two later complements must contribute
            // one more mark to the first, distinct from their shared point 0.
            if(b==9)take(left);
            else for(int a=v-1;a;a&=a-1)for(int d=w-1;d;d&=d-1)
                take(left|(a&-a)|(d&-d));
        }
    }
    cout<<"b="<<b<<" positions="<<positions<<" valid_rows="<<validrows<<" later_pairs="<<pairs
        <<" candidates="<<candidates<<" full_rank="<<full<<" fallback="<<candidates-full<<endl;
}
int main(){
    for(int i=1;i<prime;i++){
        for(int x=1;x<prime;x++)if(i*x%prime==1)inv[i]=x;
        assert(i*inv[i]%prime==1);
    }
    ofstream out("fallback.txt");
    sweep(7,out);sweep(9,out);
    out.close();assert(out);
}
