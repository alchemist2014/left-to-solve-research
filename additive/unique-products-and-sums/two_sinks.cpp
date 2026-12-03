// Exact rational slope census for two disjoint two-generator relations.
// Compile with C++17. Positive generators and all event coordinates are integers.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Labels = std::array<int,4>;

struct Result {
    int failure;
    std::vector<int> marks;
};

Result force(const std::vector<int>& labels) {
    std::map<int,int> events;
    for (int x:labels) events.emplace(x,0);
    std::vector<int> positive;
    while (!events.empty()) {
        auto [x,old] = *events.begin();
        events.erase(events.begin());
        bool unique = std::binary_search(labels.begin(),labels.end(),x);
        if (old>(unique ? 1 : 2)) return {x,positive};
        if (old==(unique ? 0 : 1)) {
            for (int y:positive) ++events[x+y];
            ++events[2*x];
            positive.push_back(x);
        }
        if (positive.size()>2000 || x>10000000)
            throw std::runtime_error("unresolved event queue");
    }
    return {0,positive};
}

struct Pair {int first, second, failure;};
int main() {
    std::vector<Pair> broken;
    for (int m=1;m<10;++m)
        for (int n=m+1;n<=10;++n)
            if (std::gcd(m,n)==1) {
                int failure=force({m,n}).failure;
                if (failure) broken.push_back({m,n,failure});
                else if (m!=1 || n!=2) return 1;
            }
    std::set<Labels> candidates;
    unsigned long generated=0;
    auto record=[&](int m,int n,int u,int v,int p,int q){
        if (std::gcd(p,q)!=1) return;
        Labels l{m*q,n*q,u*p,v*p};
        std::sort(l.begin(),l.end());
        if (std::adjacent_find(l.begin(),l.end())!=l.end()) return;
        ++generated;
        int divisor=0;
        for (int a:l) divisor=std::gcd(divisor,a);
        for (int &a:l) a/=divisor;
        candidates.insert(l);
    };
    for(auto h:broken) {
        for(auto v:broken)
            for(int p=1;p<=h.failure;++p)
                for(int q=1;q<=v.failure;++q)
                    record(h.first,h.second,v.first,v.second,p,q);
        for(int p=1;p<=h.failure;++p)
            for(int q=1;h.first*q<=14*p;++q)
                record(h.first,h.second,1,2,p,q);
    }
    for(int p=1;p<=18;++p)
        for(int q=1;q<=4;++q)
            if(q<p && p<=14*q) record(1,2,1,2,p,q);
    std::size_t fails=0;
    int max_failure=0;
    std::cout<<"broken_generator_pairs "<<broken.size()<<"\n"
             <<"raw_slope_patterns "<<generated<<"\n"
             <<"distinct_primitive_label_sets "<<candidates.size()<<"\n";
    for(auto l:candidates) {
        auto result=force(std::vector<int>(l.begin(),l.end()));
        if(result.failure) {
            ++fails;
            max_failure=std::max(max_failure,result.failure);
            continue;
        }
        std::cout<<"labels";
        for (int x:l) std::cout<<" "<<x;
        std::cout<<" marks 0";
        for (int x:result.marks) std::cout<<" "<<x;
        std::cout<<"\n";
    }
    std::cout<<"inconsistent "<<fails<<"\nmax_failure "<<max_failure<<"\n";
}
