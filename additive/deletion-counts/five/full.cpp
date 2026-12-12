// An independent full-system test. No projection to pairs of rows.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr unsigned universe = (1u<<21)-1;
constexpr unsigned F = (1u<<16)-1;
constexpr unsigned N = 1u<<16;
struct Row { unsigned mask; int partner[21],center; };
static Row rows[N],central;
static int inner[16];
static vector<unsigned> choices[N];
static long long placements,rowsOK,orderedPairs,orderedTriples,disconnected,rank3,badMedian,coincide,wrong,mate,peak[22];
int low(unsigned &v){
    int j=__builtin_ctz(v);
    v^=1u<<j;
    return j;
}
void make(Row &r, unsigned S){
    r.mask=S;
    int ord[21],k=0;
    while(S)ord[k++]=low(S);
    assert(k==15||k==16);
    r.center=k==16 ? -1:ord[7];
    for(int i=0;i<k;i++)r.partner[ord[i]]=ord[k-1-i];
}
bool precedes(const Row &a,const Row &b){
    unsigned both=a.mask&b.mask;
    while(both){
        int j=low(both);
        if(a.partner[j]>=b.partner[j])return false;
    }
    return true;
}
struct V{int a,b,c;};
int dot(V x,V y){return x.a*y.a+x.b*y.b+x.c*y.c;}
V cross(V x,V y){return {x.b*y.c-x.c*y.b,x.c*y.a-x.a*y.c,x.a*y.b-x.b*y.a};}
bool nz(V x){return x.a||x.b||x.c;}
void full(const Row &a,const Row &b,const Row &c){
    const Row* const T[]={&a,&b,&c,&central};
    V labels[]={{2,0,0},{0,2,0},{0,0,2},{0,0,0}};
    V v[21],relation={},dir={};
    int todo[21]={a.center};
    unsigned reached=1u<<a.center;
    int n=1;
    v[a.center]={1,0,0};
    for(int i=0;i<n;i++){
        int j=todo[i];
        V x=v[j];
        for(int t=0;t<4;t++){
            if(!(T[t]->mask&(1u<<j)))continue;
            int k=T[t]->partner[j];
            V s=labels[t];
            V y={s.a-x.a,s.b-x.b,s.c-x.c};
            if(!(reached&(1u<<k))){
                todo[n++]=k; v[k]=y; reached|=1u<<k;
            }else{
                V z={v[k].a-y.a,v[k].b-y.b,v[k].c-y.c};
                if(!nz(z))continue;
                if(!nz(relation)){relation=z; continue;}
                if(!nz(dir)){
                    dir=cross(relation,z);
                    if(!nz(dir))continue;
                    if(dir.c<0)dir={-dir.a,-dir.b,-dir.c};
                    if(dir.b<=0||dir.b>=dir.c||dir.a==0||dir.a>=dir.b){
                        badMedian++;return;
                    }
                }else if(dot(dir,z)!=0){rank3++;return;}
            }
        }
    }
    if(n<21){disconnected++;return;}
    // On a connected graph the loop paths give two independent relations.
    assert(nz(dir));
    int Z[21];
    for(int i=0;i<21;i++)Z[i]=dot(v[i],dir);
    for(int i=0;i<21;i++)for(int j=0;j<i;j++)
        if(Z[j]==Z[i]){coincide++;return;}
    if(!is_sorted(Z,Z+21)){wrong++;return;}
    for(unsigned R=universe^central.mask;R;){
        int x=Z[low(R)];
        for(int y:Z)if(x+y==0){mate++;return;}
    }
    int distance[210],k=0;
    for(int i=0;i<21;i++)for(int j=0;j<i;j++)distance[k++]=Z[i]-Z[j];
    sort(distance,distance+k);
    int run=1,best=1;
    for(int i=1;i<k;i++){
        run=distance[i]==distance[i-1]?run+1:1;
        best=max(best,run);
    }
    assert(best>10 && best<=20);
    peak[best]++;
}
int main(){
    vector<unsigned> all;
    for(unsigned h=0;h<N;h++)if(__builtin_popcount(h)==6)all.push_back(h);
    // The last two omissions contain the least core mark and five
    // others each. Generate their unordered partitions, trying the
    // unique orientation determined by the median ranks.
    for(unsigned a:all)if(a&1)for(unsigned b:all)
        if(b>a&&(a&b)==1)choices[a].push_back(b);
    int sign[N];
    for(unsigned core=1;core<=universe;core+=2){
        if(__builtin_popcount(core)!=16)continue;
        placements++;
        make(central,core);
        unsigned z=core;
        for(int &x:inner)x=low(z);
        for(unsigned a:all){
            unsigned e=universe;
            for(unsigned m=a;m;)e^=1u<<inner[low(m)];
            Row &r=rows[a];
            make(r,e);
            sign[a]=precedes(r,central)?-1:(precedes(central,r)?1:0);
            rowsOK+=sign[a]!=0;
        }
        for(unsigned x:all){
            if(!(x&1)||sign[x]!=1)continue;
            for(unsigned y:choices[x]){
                if(sign[y]!=1)continue;
                unsigned i=x,j=y;
                if(rows[i].center>rows[j].center)swap(i,j);
                const Row &b=rows[i],&c=rows[j];
                if(b.center==c.center||!precedes(b,c))continue;
                ++orderedPairs;
                unsigned mandatory=F^(x|y);
                for(unsigned w=x|y;w;){
                    unsigned m=mandatory|(1u<<low(w));
                    if(sign[m]==0)continue;
                    const Row &a=rows[m];
                    if(a.center>=b.center||!precedes(a,b)||!precedes(a,c))continue;
                    ++orderedTriples;
                    full(a,b,c);
                }
            }
        }
    }
    long long survived=0;for(long long v:peak)survived+=v;
    assert(placements==15504);
    assert(orderedTriples==rank3+badMedian+disconnected+coincide+wrong+mate+survived);
    cout<<"placements "<<placements<<"\nconsistent "<<rowsOK<<"\nlater "<<orderedPairs
        <<"\ntriples "<<orderedTriples<<"\nrank_three "<<rank3<<"\nmedian "<<badMedian
        <<"\ndisconnected "<<disconnected<<"\ncoincidence "<<coincide
        <<"\norder "<<wrong<<"\nexterior_mate "<<mate<<"\n";
    for(int d=1;d<22;d++)if(peak[d])cout<<"multiplicity "<<d<<" count "<<peak[d]<<"\n";
}
