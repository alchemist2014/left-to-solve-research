// Enumerate every extension of a designated four-coin projected block.
// Each column counts normalized choices of the four lifts and the unordered
// exterior list, identifying signs only on exterior coins.
#include <array>
#include <algorithm>
#include <bitset>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdint>
using namespace std;

template <int n>
struct Enumerate {
    static constexpr int N=(1<<n)+10,M=N/2;
    using Bits=bitset<N>;
    array<int,n> coins{};
    uint64_t count=0,extra=0,two_odd=0,fail=0;
    array<uint64_t,16> per{},bad{};
    int mask=0;
    static Bits rot(Bits u, int x) { return (u<<x)|(u>>(N-x)); }
    static Bits advance(Bits a,int x) {
        return a & rot(a,x) & rot(a,N-x);
    }
    static int fold(int a) { a%=N; return min(a,N-a); }
    void check(){
        Bits sums;
        sums.set(0);
        array<bool,M+1> present{};
        int odd=0;
        for(int x:coins){
            Bits shifted=rot(sums,x);
            assert((sums & shifted).none());
            sums |= shifted;
            odd+=x%2;
            present[fold(x)]=true;
        }
        assert(sums.count()==(1u<<n));
        ++count;
        ++per[mask];
        bool three=false, four=false;
        for(int x:coins){
            if(x%2==0 && gcd(x/2,M)==1 && present[fold(2*x)] && present[fold(4*x)])three=true;
            if(gcd(x,N)==1 && present[fold(2*x)] && present[fold(4*x)] && present[fold(8*x)])four=true;
        }
        if(odd>=2){++two_odd; if(!four)++fail;}
        if(!three){++extra;++bad[mask];}
        if(n>=7){assert(three);assert(odd<2||four);}
    }
    void search(int dep, Bits legal, Bits choices){
        choices &= legal;
        if(choices.count()<unsigned(n-dep))return;
        for(size_t x=choices._Find_first();x<N;x=choices._Find_next(x)){
            choices.reset(x);
            coins[dep]=int(x);
            if(dep+1==n)check();
            else search(dep+1,advance(legal,int(x)),choices);
        }
    }
    void run(){
        Bits choices;
        for(int i=1;i<M;++i)choices.set(i);
        for(mask=0;mask<16;++mask){
            Bits legal;
            legal.set();legal.reset(0);
            for(int i=0;i<4;++i){
                int x=1<<i;
                if((x%2)!=((mask>>i)&1))x+=M;
                assert(legal[x]);
                coins[i]=x;
                legal=advance(legal,x);
            }
            search(4,legal,choices);
        }
        cout<<"{\"n\":"<<n<<",\"modulus\":"<<N<<",\"normalized_systems\":"<<count
            <<",\"no_even_triple\":"<<extra<<",\"at_least_two_odd\":"<<two_odd
            <<",\"multi_odd_without_unit_four\":"<<fail<<",\"by_mask\":[";
        for(int i=0;i<16;++i)cout<<(i?",":"")<<per[i];
        cout<<"],\"no_even_triple_by_mask\":[";
        for(int i=0;i<16;++i)cout<<(i?",":"")<<bad[i];
        cout<<"]}"<<flush;
    }
};
int main(){
    cout<<"[\n";
    Enumerate<6>().run();cout<<",\n";
    Enumerate<7>().run();cout<<",\n";
    Enumerate<8>().run();cout<<",\n";
    Enumerate<9>().run();cout<<"\n]\n";
}
