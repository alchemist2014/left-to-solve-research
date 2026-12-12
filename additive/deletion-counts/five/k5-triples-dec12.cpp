#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct Row {
    int e,med; bool legal,positive;
    unsigned char mate[21];
    void init(int mask){
        e=mask;
        int q[21]={},n=0;
        for (int x=e;x;x&=x-1) q[n++]=__builtin_ctz(x);
        assert(n==15||n==16);
        med=n==15?q[7]:-1;
        for(int i=0;i<n;i++)mate[q[i]]=q[n-i-1];
    }
};
bool before(const Row& u, const Row& v){
    if(u.med>=0&&v.med>=0&&u.med>=v.med)return false;
    for(int q=u.e&v.e;q;q&=q-1){
        int i=__builtin_ctz(q);
        if(u.mate[i]>=v.mate[i])return false;
    }
    return true;
}
constexpr int M=65535,A=2097151;
long long pos,valid, later, pairs, candidates, tripleomit;
// Given two noncentral rows with positive second sum, propagate two
// independent coefficients starting at their median loops. In the
// mixed case write the two medians as -d and e. Otherwise use d and
// d+e. A repeated visit gives a necessary equation a*d+b*e=0.
struct Vec { int x,y; };
bool feasible(const Row& center, const Row& v, const Row& w, bool mixed=false) {
    Vec z[21]; int seen=(1<<v.med)|(1<<w.med), q[21]={v.med,w.med}, stop=2;
    z[v.med]={mixed?-1:1,0}; z[w.med]={mixed?0:1,1};
    int p=0,r=0; // a positive solution (d,e) if a ratio is forced
    for(int h=0;h<stop;h++){
        int i=q[h];
        for(const auto *t:{&center,&v,&w})if(t->e>>i&1){
            int j=t->mate[i];
            Vec a0=t==&center ? Vec{0,0}:z[t->med];
            Vec value={2*a0.x-z[i].x,2*a0.y-z[i].y};
            if(!(seen>>j&1)){
                z[j]=value;
                seen|=1<<j; q[stop++]=j;
            }else{
                int a=value.x-z[j].x,b=value.y-z[j].y;
                if(!a&&!b)continue;
                if(a*b>=0 || a*p+b*r!=0)return false;
                p=abs(b);r=abs(a);
            }
        }
    }
    int i=__builtin_ctz(seen);
    for(int bits=seen&(seen-1);bits;bits&=bits-1){
        int j=__builtin_ctz(bits),x=z[j].x-z[i].x,y=z[j].y-z[i].y;
        if(p ? x*p+y*r<=0 : x<=0 && y<=0)return false;
        i=j;
    }
    return true;
}
long long possible=0, with_u=0;
int main(){
    ofstream out("fallback.txt");
    vector<Row> rs(M+1);
    vector<int> masks;
    vector<vector<int>> next(M+1);
    for (int x=1;x<=M;x++)if(__builtin_popcount(x)==6) masks.push_back(x);
    for(int v:masks)if(v&1)for(int w:masks)if((v&w)==1)next[v].push_back(w);
    for (int O=0;O<=A;O+=2)if(__builtin_popcount(O)==5){
        pos++;
        int core[16],n=0;
        for(int x=A^O;x;x&=x-1)core[n++]=__builtin_ctz(x);
        Row center;
        center.init(A^O);
        vector<int> active;
        for(int x:masks){
            int e=A;
            for(int y=x;y;y&=y-1)e^=1<<core[__builtin_ctz(y)];
            Row &t=rs[x];
            t.init(e);
            t.positive=before(center,t);
            if(t.positive && (x&1)) active.push_back(x);
            t.legal=t.positive || before(t,center);
            valid += t.legal;
        }
        later+=active.size();
        for(int v:active)for(int w:next[v]){
            if(!rs[w].positive||!before(rs[v],rs[w]))continue;
            pairs++;
            bool checked=false;
            // v and w omit the minimum. Their intersection consists of
            // it alone. The first row must omit the five points outside
            // their union and exactly one additional point from it.
            for(int y=v|w;y;y&=y-1){
                int u=(M^(v|w))|(y&-y);
                auto &t=rs[u];
                if(!t.legal||!before(t,rs[v])||!before(t,rs[w]))continue;
                if(!checked){
                    with_u++;checked=true;
                    if(!feasible(center,rs[v],rs[w]))break;
                    possible++;
                }
                bool mixed=!t.positive;
                if(!feasible(center,t,rs[v],mixed)||!feasible(center,t,rs[w],mixed))continue;
                candidates++; tripleomit+=u&1;
                out<<O<<" "<<u<<" "<<v<<" "<<w<<"\n";
            }
        }
    }
    out.close(); assert(out);
    cout<<"pos="<<pos<<" valid="<<valid<<" later="<<later<<" pairs="<<pairs<<" with_u="<<with_u<<" possible="<<possible<<" candidates="<<candidates<<" tripleomit="<<tripleomit<<"\n";
}
