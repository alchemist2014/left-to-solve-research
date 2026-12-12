#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#include <unordered_map>
using U = uint64_t;
constexpr int maxwords=9;
using Mask=std::array<U,maxwords>;
using Tuple=std::array<int,9>;

#include "sieve.inc"
struct Search {
    int n, N, M, nw, cw; bool use_sieve;
    Sieve largeS,smallS;
    int transforms[262][262]{};
    std::array<Mask,262> compat;
    std::vector<int> units;
    std::set<Tuple> found, predicted;
    Tuple selected{};
    std::array<uint64_t,10> nodes{};
    uint64_t leaves=0, roots=0;
    explicit Search(int rank, bool sieve) : n(rank),N((1<<n)+10),M(N/2),nw((N+63)/64),cw((M+63)/64), use_sieve(sieve) {
        if(use_sieve){largeS.build(n,N,n==9?29:(n==8?19:23)); smallS.build(n,N,n==9?18:(n==8?14:6));}
        for (int u=1;u<M;++u) if(std::gcd(u,N)==1) units.push_back(u);
    }
    int fold(int value) const { int r=value%N; return std::min(r,N-r); }
    Tuple canonical(const Tuple& t) const {
        Tuple best; best.fill(999);
        for(int u:units) {
            Tuple out{};
            for(int i=0;i<n;++i) out[i]=fold(t[i]*u);
            std::sort(out.begin(),out.begin()+n); best=std::min(best,out);
        }
        return best;
    }
    static void set(Mask& m,int x){m[x>>6]|=U(1)<<(x&63);}
    static void clear(Mask& m,int x){m[x>>6]&=~(U(1)<<(x&63));}
    static bool bit(const Mask&m,int x) { return m[x>>6]>>(x&63)&1; }
    void make_predictions(int i,int total,Tuple t) {
        if(i==n) {
            int odd=0; for(int j=0;j<n;++j)odd+=t[j]%2;
            if(odd>=2) predicted.insert(canonical(t));
            return;
        }
        for(int x=total;x<=4;++x) { t[i]=(1<<i)+x; make_predictions(i+1,total+x,t); }
    }
    struct Circular {
        U w[2*maxwords+4]{};
        Circular(const Mask&m,int N,int nw) {
            int block=N/64, off=N%64;
            for(int i=0;i<nw;++i) {
                w[i]|=m[i]; w[i+block]|=m[i]<<off;
                if(off) w[i+block+1]|=m[i]>>(64-off);
            }
        }
        U at(int i) const {
            int k=i>>6, j=i&63;
            return j? (w[k]>>j)|(w[k+1]<<(64-j)) : w[k];
        }
    };
    Mask extend(const Mask& allowed,const Circular& cyc,int x) const {
        Mask result{};
        for(int j=0;j<nw;++j)
            result[j]=allowed[j]&cyc.at(64*j+x)&cyc.at(64*j+N-x);
        return result;
    }
    void dfs(int depth,const Mask& allowed,Mask candidates,int odd,U pc,U sc) {
        ++nodes[depth];
        unsigned lg=~0u,sm=~0u;
        if(use_sieve) { auto lp=largeS.next_class.find(pc); auto sp=smallS.next_class.find(sc);
        if(lp==largeS.next_class.end()||sp==smallS.next_class.end())return;
        lg=lp->second;sm=sp->second; }
        int count=0; for(int j=0;j<cw;++j) {
            candidates[j]&=allowed[j];count+=__builtin_popcountll(candidates[j]);
        }
        int need=n-depth;
        if(count<need || odd+need<2) return;
        if(need==1) {
            for(int j=0;j<cw;++j)while(candidates[j]) {
                int x=j*64+__builtin_ctzll(candidates[j]);candidates[j]&=candidates[j]-1;
                if(odd+(x%2)<2)continue;
                if(use_sieve && (!(lg&largeS.class_bits[x]) || !(sm&smallS.class_bits[x])))continue;
                selected[depth]=x;
                ++leaves; found.insert(canonical(selected));
            }
            return;
        }
        Circular cyc(allowed,N,nw);
        for(int j=0;j<cw;++j)while(candidates[j] && count>=need) {
            int x=j*64+__builtin_ctzll(candidates[j]);candidates[j]&=candidates[j]-1; --count;
            if(use_sieve && (!(lg&largeS.class_bits[x]) || !(sm&smallS.class_bits[x]))) continue;
            Mask next{};for(int l=j;l<cw;++l)next[l]=candidates[l]&compat[x][l];
            selected[depth]=x;
            dfs(depth+1,extend(allowed,cyc,x),next,odd+x%2,pc+largeS.codes[x],sc+smallS.codes[x]);
        }
    }
    void branch(int a,int lo,int hi) {
        selected[0]=a;
        std::vector<int> universe;
        for(int x=a;x<M;++x) {
            if(a==2 && std::gcd(x,N)==1)continue;
            if(x%2==0 && std::gcd(x,N)>10) continue;
            universe.push_back(x);
        }
        for(int x:universe) for(int u:units) if(fold(x*u)==a)
            for(int y:universe) transforms[x][y]=fold(y*u);
        Mask start{};for(int x=1;x<N;++x)set(start,x);
        Circular ring(start,N,nw);
        Mask first=extend(start,ring,a);
        Circular two(first,N,nw);
        for(int b:universe) {
            if(b<=a||b<lo||b>hi||!bit(first,b)) continue;
            auto compatible=[&](int x,int y) {
                if (std::gcd(std::gcd(x,y),M)>5) return false;
                int r=transforms[x][y],t=transforms[y][x];
                return (!r||r>=b)&&(!t||t>=b);
            };
            if(!compatible(a,b)) continue;
            for(auto& mask:compat) mask.fill(0);
            Mask c{};
            for(int x:universe) if(x>b && compatible(a,x)&&compatible(b,x))set(c,x);
            for(int x:universe) if(bit(c,x)) for(int y:universe)
                if(y>x && bit(c,y)&&compatible(x,y))set(compat[x],y);
            selected[1]=b;
            ++roots; dfs(2,extend(first,two,b),c,(a%2)+(b%2),largeS.codes[a]+largeS.codes[b],smallS.codes[a]+smallS.codes[b]);
            if(b%10==0) std::cerr<<"rank "<<n<<" anchor "<<a<<" completed through "<<b<<" nodes7 "<<nodes[7]<<"\n";
        }
    }
    void print(int lo,int hi) const {
        int hits=0,extra=0; std::set<Tuple> unmatched;
        for(const auto&t:found) {if(predicted.count(t))++hits;else {++extra;unmatched.insert(t);}}
        std::cout<<"{\"n\":"<<n<<",\"sieve\":"<<(use_sieve?"true":"false")<<",\"second_range\":["<<lo<<","<<hi<<"],\"visited_roots\":"<<roots
                 <<",\"nodes\":[";
        for(int j=0;j<=n;++j)std::cout<<(j?",":"")<<nodes[j];
        std::cout<<"],\"leaves\":"<<leaves<<",\"predicted_orbits\":"<<predicted.size()
                 <<",\"matching_orbits\":"<<hits<<",\"other_orbits\":"<<extra<<",\"orbits\":[";
        bool first=true;for(const auto&t:found) {if(!first)std::cout<<",";first=false;std::cout<<"[";
            for(int j=0;j<n;++j)std::cout<<(j?",":"")<<t[j];std::cout<<"]";}
        std::cout<<"]}\n";
    }
};

int main(int argc,char**argv) {
    if(argc!=5)return 2;
    int n=std::atoi(argv[1]),lo=std::atoi(argv[2]),hi=std::atoi(argv[3]);
    if(n<7||n>9||lo<2||hi>261)return 2;
    Search search(n,std::atoi(argv[4])!=0);
    search.make_predictions(0,0,Tuple{});
    search.branch(1,lo,hi);
    for(auto& row:search.transforms)std::fill(std::begin(row),std::end(row),0);
    search.branch(2,lo,hi);search.print(lo,hi);
}
