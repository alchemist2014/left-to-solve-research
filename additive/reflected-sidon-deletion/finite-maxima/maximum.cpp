// Exact maximum independent subset of each lifted set, with two repetition conventions.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Mask = std::uint32_t;

struct Solver {
    std::vector<Mask> edges;
    int incumbent = 0;
    void visit(Mask possible) {
        int bound = std::popcount(possible);
        if (bound <= incumbent) return;
        for (Mask e : edges) {
            if ((e & possible) != e) continue;
            for (Mask bits=e; bits; bits &= bits-1) visit(possible & ~(bits & -bits));
            return;
        }
        incumbent = bound;
    }
};

int main(int argc,char** argv) {
    const int weight=argc==2?std::atoi(argv[1]):1;
    if (weight<=0 || weight>1000) return 4;
    std::string family;
    int q,v,k;
    while (std::cin >> family >> q >> v >> k) {
        if (k>30) return 2;
        std::vector<int> line(k);
        for (auto& x : line) std::cin >> x;
        const bool full=q<=11;
        int lifts=0, all_min=k, all_max=0, distinct_min=k, distinct_max=0, interval_min=k;
        std::vector<int> hist(k+1), hist_dist(k+1);
        for (int a=1; a<v; ++a) {
            if (std::gcd(a,v)!=1 || (!full && a>8 && a!=v-1)) continue;
            for (int b=0; b<v; ++b) {
                if (!full && b>3 && b!=v/3 && b!=v/2 && b!=v-1) continue;
                std::vector<int> t(k), index(v+1,-1);
                for (int j=0;j<k;++j) t[j]=(line[j]*a+b+v-1)%v+1;
                std::sort(t.begin(),t.end());
                for (int j=0;j<k;++j) index[t[j]]=j;
                Solver all,distinct;
                for (int i=0;i<k;++i) for (int j=(weight==1?i:0);j<k;++j) for (int h=j;h<k;++h) {
                    int s=weight*t[i]+t[j]+t[h];
                    if (s>v) break;
                    if (index[s]<0) continue;
                    Mask e=(1u<<i)|(1u<<j)|(1u<<h)|(1u<<index[s]);
                    all.edges.push_back(e);
                    if (i!=j && i!=h && j<h) distinct.edges.push_back(e);
                }
                std::sort(all.edges.begin(),all.edges.end(),[](Mask x,Mask y){
                    return std::popcount(x)<std::popcount(y);
                });
                int high=std::count_if(t.begin(),t.end(),[v,weight](int x){return (weight+2)*x>v;});
                all.incumbent=distinct.incumbent=high;
                all.visit((1u<<k)-1); distinct.visit((1u<<k)-1);
                if (all.incumbent>distinct.incumbent) return 3;
                ++lifts; ++hist[all.incumbent]; ++hist_dist[distinct.incumbent];
                all_min=std::min(all_min,all.incumbent);all_max=std::max(all_max,all.incumbent);
                distinct_min=std::min(distinct_min,distinct.incumbent);distinct_max=std::max(distinct_max,distinct.incumbent);
                interval_min=std::min(interval_min,high);
            }
        }
        std::cout<<family<<" "<<q<<" "<<v<<" "<<k<<" "<<lifts<<" "<<interval_min<<" "<<all_min<<" "<<all_max<<" "<<distinct_min<<" "<<distinct_max;
        for (int value:hist) std::cout<<" "<<value;
        for (int value:hist_dist) std::cout<<" "<<value;
        std::cout<<"\n";
    }
}
