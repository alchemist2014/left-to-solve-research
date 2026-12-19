// G++ or Clang with 128-bit integers. Optional OpenMP over the first gap.
// Lists connected rulers, normalized by translation and reflection, with
// at least required short differences in [1,target] and diameter <= bound.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>
using W = __uint128_t;
using U = std::uint64_t;
struct Bits {
    W a, b, c=0;
    Bits shift(int g) const { return {a<<g, (b<<g)|(a>>(128-g)),(c<<g)|(b>>(128-g))}; }
    Bits drop(int g) const { return {(a>>g)|(b<<(128-g)), (b>>g)|(c<<(128-g)), c>>g}; }
    Bits operator|(Bits y) const { return {a|y.a,b|y.b,c|y.c}; }
};
static W small(int t) { return (~W(0)>>(127-t)) & ~W(1); }
static int first(W x) {
    return U(x) ? std::countr_zero(U(x)) : 64+std::countr_zero(U(x>>64));
}
static int pop(W x) { return std::popcount(U(x))+std::popcount(U(x>>64)); }
static int pairs(int n) { return n*(n-1)/2; }
struct Engine {
    using Row = std::array<int,21>;
    int n, t, b, required, second_lo=1, second_hi=127;
    W goal;
    Row points{};
    U nodes=0;
    std::vector<Row> rows;
    Engine(int n_,int t_,int b_,int q):n(n_),t(t_),b(b_),required(q),goal(small(t_)) {}
    void visit(int p, Bits back, Bits used, Bits forbidden) {
        ++nodes;
        int last=points[p-1], rem=n-p;
        const W free=goal&~used.a;
        int shortfall=required-t+pop(free);
        const int spare=pairs(n)-pairs(p)-shortfall;
        if (spare<0 || !free) return;
        const int end=std::min(p-1,spare/rem);
        int limit=std::min(b-rem+1,points[end]+t)-last;
        if (limit<1) return;
        W choices=small(limit)&~forbidden.a;
        if (p==2) choices &= small(second_hi)&~small(second_lo-1);
        if (!choices) return;
        if (rem==1) {
            if (required==t) choices &= free & -free;
            while (choices) {
                int g=first(choices);
                choices &= choices-1;
                if (points[1]>=g) continue;
                if (pop((back.a<<g)&goal)<shortfall) continue;
                points[p]=last+g;
                rows.push_back(points);
            }
            return;
        }
        // All later marks must individually be admissible against the prefix.
        // The last gap must exceed the first and must be an unused distance.
        W ends=free & ~small(points[1]);
        if (!ends) return;
        if (b<=255) {
            // With fewer than p long pairs left, all future positions
            // must fit within t of points[spare].
            if (spare<p) {
                int reach=points[spare]+t-last;
                if (reach<rem || pop(small(reach)&~forbidden.a)<rem) return;
            }
        } else {
            // Sum lower bounds on long pairs over all prefix points.
            const int h=first(ends);
            if(last+h+rem-1>b) return;
            int budget=spare;
            W available=goal&~forbidden.a;
            for(int i=0;i<p;++i) {
                const int reach=points[i]+t-last;
                int count=reach>0 ? pop(available&small(reach)) : 0;
                if(count>=rem) {
                    if(reach>=h && pop(available&small(reach-h))>=rem-1)
                        break;
                    count=rem-1;
                }
                budget-=rem-count;
                if(budget<0) return;
            }
        }
        while (choices) {
            int g=first(choices);
            choices &= choices-1;
            points[p]=last+g;
            Bits extra=back.shift(g);
            Bits next=used|extra;
            visit(p+1,extra|Bits{1,0},next,forbidden.drop(g)|next);
        }
    }
    void start(int g) {
        if (g>b-n+2) return;
        points[1]=g;
        Bits single{W(1)<<g,0};
        visit(2,single|Bits{1,0},single,single);
    }
};
int parse(std::string_view s,int low,int high) {
    int x=0;
    auto [end,err]=std::from_chars(s.data(),s.data()+s.size(),x);
    if (err!=std::errc{} || end!=s.data()+s.size() || x<low || x>high)
        throw std::invalid_argument("input outside allowed range");
    return x;
}
int main(int argc,char** argv) try {
    if(argc!=5 && argc!=9)
        throw std::invalid_argument("usage: wide n(3..20) t(1..127) span(1..383) required(1..t) [first_lo first_hi second_lo second_hi]");
    int n=parse(argv[1],3,20), t=parse(argv[2],1,127), b=parse(argv[3],1,383), q=parse(argv[4],1,t);
    int lo=1,hi=t,slo=1,shi=t;
    if(argc==9) {
        lo=parse(argv[5],1,t); hi=parse(argv[6],lo,t);
        slo=parse(argv[7],1,t); shi=parse(argv[8],slo,t);
    }
    std::vector<Engine> work;
    for(int k=lo;k<=hi;++k) {
        auto &e=work.emplace_back(n,t,b,q);
        e.second_lo=slo; e.second_hi=shi;
    }
    #ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic,1)
    #endif
    for(int k=lo;k<=hi;++k) work[k-lo].start(k);
    std::cout<<"{\"n\":"<<n<<",\"target\":"<<t<<",\"bound\":"<<b<<",\"required\":"<<q;
    if(argc==9) std::cout<<",\"gaps\":["<<lo<<","<<hi<<","<<slo<<","<<shi<<"]";
    std::cout<<",\"solutions\":[";
    U count=0,nodes=0;
    for(auto &e:work) {
        nodes += e.nodes;
        for(const auto &a:e.rows) {
            std::cout<<(count++?",\n[":"[");
            for(int i=0;i<n;++i) std::cout<<(i?",":"")<<a[i];
            std::cout<<"]";
        }
    }
    std::cout<<"],\"nodes\":"<<nodes<<",\"count\":"<<count<<"}\n";
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 2;
}
