// Mixed monoid expressions for marks involved in a concrete pair-count obstruction.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;

constexpr int bound=729;
constexpr int words=(bound+64)/64;
using Bits=array<uint64_t,words>;
vector<Bits> divisor_bits(20000);
vector<int> divisors_filtered[20000];

// Sorted events in integer coordinates, with dense counts and a min heap.
// Future contradictions among marks already chosen are irreversible.
struct EventData{
    int seen[100000]{}, count[100000]{}, epoch=0;
    int heap[4096]{}, hsize=0;
    int left[100000][3]{},right[100000][3]{};
    vector<int> obs;
    template<bool keep> int run(const int* seeds,int count_seed) {
        ++epoch;hsize=0; int marker[128],n=0;
        auto add=[&](int x,int a,int b) {
            if(x>=100000) throw runtime_error("unresolved value");
            if(seen[x]!=epoch){seen[x]=epoch;count[x]=0;heap[hsize++]=x;push_heap(heap,heap+hsize,greater<int>{});}
            if(a) {
                if constexpr(keep){int num=count[x];if(num<3){left[x][num]=a;right[x][num]=b;}}
                ++count[x];
                if(count[x]>=3 || (count[x]>=2 && binary_search(seeds,seeds+count_seed,x))){
                    if constexpr(keep){
                        obs.clear();for(int j=0;j<count[x] && j<3;++j){obs.push_back(left[x][j]);obs.push_back(right[x][j]);}
                        sort(obs.begin(),obs.end());obs.erase(unique(obs.begin(),obs.end()),obs.end());
                    }
                    return false;
                }
            }
            return true;
        };
        for(int i=0;i<count_seed;++i)add(seeds[i],0,0);
        while(hsize){
            pop_heap(heap,heap+hsize,greater<int>{});
            int x=heap[--hsize]; bool label=binary_search(seeds,seeds+count_seed,x);
            if((label && !count[x])||(!label && count[x]==1)){
                if(n==120 || hsize+122>=4096)throw runtime_error("unresolved support");
                for(int j=0;j<n;++j)if(!add(x+marker[j],marker[j],x))return x+marker[j];
                if(!add(2*x,x,x))return 2*x;
                marker[n++]=x;
            }
        }
        if constexpr(keep) obs.assign(marker,marker+n);
        return 0;
    }
};
EventData events;

// If no new label b,c participates in any monoid expression for the old
// offending marks, they persist and their forbidden old pairs still exist.
// Store the positive remainders at which at least one b,c must participate.
vector<int> mixed_remainders(const vector<int>& endpoints,int d,int a){
    vector<int> h;
    for(int s:endpoints)for(int i=s;i>a;i-=d)for(int j=i;j>a;j-=a)h.push_back(j);
    sort(h.begin(),h.end());h.erase(unique(h.begin(),h.end()),h.end());return h;
}
// Singleton obstruction from 1+9=3+7=5+5. When the other base label
// already supplies a mixed expression this obstruction imposes no cut.
bool single_escaped(int x,int other){
    for(int j=1;j<=9;++j)if(j*x%other==0)return true;
    return false;
}

struct Cut{
    vector<int> h;
    Bits base{};
    void init(vector<int> v){h=move(v);for(int x:h){if(x>=(int)divisor_bits.size())throw runtime_error("remainder limit");
        for(int k=0;k<words;++k)base[k]|=divisor_bits[x][k];}}
    void restrict_row(int b,Bits& valid)const{
        if(base[b/64]>>(b%64)&1)return;
        Bits mask=base;
        for(int x:h)for(int j=x-b;j>b;j-=b)for(int c:divisors_filtered[j])if(c>b)mask[c/64]|=uint64_t(1)<<(c%64);
        for(int k=b/64;k<words;++k)valid[k]&=mask[k];
    }
};
int main(int argc,char**argv){
    int lo=argc>1?atoi(argv[1]):1,hi=argc>2?atoi(argv[2]):bound, B=argc>3?atoi(argv[3]):bound;
    if(lo<1||B>bound||hi>B)throw runtime_error("bad bounds");
    for(int c=1;c<=B;++c)for(int j=c;j<(int)divisor_bits.size();j+=c){divisor_bits[j][c/64]|=uint64_t(1)<<(c%64);divisors_filtered[j].push_back(c);}
    uint64_t raw=0,primitive=0,fail=0,finite=0;int maximum=0;
    for(int d=lo;d<=hi;++d)for(int a=d+1;a<=B-2;++a){
        int pair[]={d,a};int p=events.run<true>(pair,2);
        vector<Cut> cuts;
        auto putcut=[&](const vector<int>& src){Cut c;c.init(mixed_remainders(src,d,a));cuts.push_back(move(c));};
        if(p)putcut(events.obs);
        for(auto [x,y]:{std::pair{d,a},std::pair{a,d}})if(!single_escaped(x,y))putcut({x,3*x,5*x,7*x,9*x});
        sort(cuts.begin(),cuts.end(),[](auto&u,auto&v){return u.h.size()<v.h.size();});
        int pairg=gcd(d,a);
        for(int b=a+1;b<B;++b){
            Bits valid{};for(int k=b/64;k<=(B/64);++k)valid[k]=~uint64_t(0);
            valid[b/64]&=~uint64_t(0)<<(b%64);valid[b/64]&=~(uint64_t(1)<<(b%64));
            if(B%64!=63)valid[B/64]&=(uint64_t(1)<<(B%64+1))-1;
            for(auto&cut:cuts)cut.restrict_row(b,valid);
            int common=gcd(pairg,b);
            for(int k=b/64;k<=B/64;++k)for(auto choices=valid[k];choices;choices&=choices-1){
                int c=64*k+countr_zero(choices);++raw;
                if(common!=1 && gcd(common,c)>1)continue;
                ++primitive;int labels[]={d,a,b,c};int f=events.run<false>(labels,4);
                if(f){++fail;maximum=max(maximum,f);}
                else{++finite;cout<<"finite "<<d<<" "<<a<<" "<<b<<" "<<c<<"\n";}
            }
        }
    }
    cout<<"range "<<lo<<" "<<hi<<" bound "<<B<<" raw "<<raw<<" primitive "<<primitive<<" fail "<<fail<<" finite "<<finite<<" latest "<<maximum<<"\n";
}
