#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>

// Enumerate sign-folded exterior labels in increasing order.
template<int n> class Enumerator {
    static constexpr int N=(1<<n)+10, M=N/2;
    using Bits = std::bitset<N>;
    std::array<int,n> coins{};
    int mask=0;
    static Bits rotate(const Bits& b,int d) { return (b<<d)|(b>>(N-d)); }
    static Bits advance(const Bits& legal,int x) {
        return legal & rotate(legal,x) & rotate(legal,N-x);
    }
    void search(int depth, Bits legal, Bits choices) {
        if(depth==n) {
            std::cout<<n<<','<<mask;
            for(int i=5;i<n;i++) std::cout<<','<<coins[i];
            std::cout<<'\n';
            return;
        }
        choices &= legal;
        if(choices.count()<static_cast<unsigned>(n-depth)) return;
        for(auto x=choices._Find_first();x<N;x=choices._Find_next(x)){
            choices.reset(x);
            coins[depth]=x;
            search(depth+1, advance(legal,x), choices);
        }
    }
public:
    void run(){
        Bits choices;
        for(int i=1;i<M;i++) choices.set(i);
        for(mask=0;mask<32;mask++){
            Bits legal;
            legal.set();
            legal.reset(0);
            bool ok=true;
            for(int j=0;j<5;j++){
                int x=1<<j;
                if(x%2!=((mask>>j)&1)) x+=M;
                if(!legal[x]) {ok=false;break;}
                coins[j]=x;
                legal=advance(legal,x);
            }
            if(ok) search(5,legal,choices);
        }
    }
};
int main() {
    Enumerator<5>().run(); Enumerator<6>().run(); Enumerator<7>().run();
    Enumerator<8>().run(); Enumerator<9>().run(); Enumerator<10>().run();
}
