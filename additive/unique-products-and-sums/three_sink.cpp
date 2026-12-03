// Four positive singleton labels at unordered pair-sum cap two.
// This checker deliberately accepts any triple with three internal short relations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using std::array;
using std::vector;
using Labels = array<int,4>;

struct Outcome {
    int first_rejection;
    vector<int> positive_marks;
};

Outcome force(const vector<int>& labels) {
    std::map<int,int> events;
    for(int label : labels) events[label] = 0;
    vector<int> marks;
    while(!events.empty()) {
        const auto [x,prior] = *events.begin();
        events.erase(events.begin());
        const bool prescribed = std::binary_search(labels.begin(),labels.end(),x);
        if(prior > (prescribed ? 1 : 2)) return {x,{}};
        if((prescribed && prior==0) || (!prescribed && prior==1)) {
            for(int y : marks) ++events[x+y];
            ++events[2*x];
            marks.push_back(x);
        }
        if(x>1000000 || marks.size()>2000) throw std::runtime_error("unresolved recurrence");
    }
    return {0,marks};
}

bool internal_relation(int x,int y,int z) {
    for(int n=1;n<=10;++n) {
        int limit=n*x;
        for(int j=0;j<=limit;j+=z) if((limit-j)%y==0) return true;
    }
    return false;
}

int main() {
    std::uint64_t triples=0,primitive=0,internal=0,finite_bases=0,
        trials=0,fails=0,finite=0,before_smallest=0;
    int last_failure=0,largest_base_failure=0;
    std::set<Labels> endings;
    for(int a=1;a<=98;++a) for(int b=a+1;b<=99;++b) for(int c=b+1;c<=100;++c) {
        ++triples;
        if(std::gcd(std::gcd(a,b),c)!=1) continue;
        ++primitive;
        if(!internal_relation(a,b,c) || !internal_relation(b,a,c) || !internal_relation(c,a,b)) continue;
        ++internal;
        Outcome base = force({a,b,c});
        int numerator_limit=base.first_rejection;
        largest_base_failure=std::max(largest_base_failure,base.first_rejection);
        int x_limit=base.first_rejection;
        if(!base.first_rejection) {
            ++finite_bases;
            if(base.positive_marks==vector<int>{1,2}) x_limit=7;
            else if(base.positive_marks==vector<int>{1,2,3}) x_limit=9;
            else throw std::runtime_error("unclassified finite precursor");
            numerator_limit=10*x_limit;
        }
        // The outside short relation says that k*num is in <a,b,c> for
        // a positive k with k*den<=10. Compute reachability by dynamic programming.
        vector<bool> monoid(10*numerator_limit+1,false);
        monoid[0]=true;
        for(int s=1;s<(int)monoid.size();++s)
            for(int step : {a,b,c}) if(s>=step && monoid[s-step]) monoid[s]=true;
        for(int den=1;den<=10;++den) for(int num=1;num<=numerator_limit && num<=den*x_limit;++num) {
            if(std::gcd(num,den)!=1 || num==den*a || num==den*b || num==den*c) continue;
            bool reached=false;
            for(int k=1;k*den<=10;++k) if(monoid[k*num]) reached=true;
            if(!reached) continue;
            ++trials;
            if(num<den*a) ++before_smallest;
            Labels key{den*a,den*b,den*c,num};
            std::sort(key.begin(),key.end());
            // No large global set is required. A normalized quadruple belongs to
            // up to four choices of base, all of which are tested independently.
            Outcome result=force(vector<int>(key.begin(),key.end()));
            if(result.first_rejection) {
                ++fails;
                last_failure=std::max(last_failure,result.first_rejection);
            } else {
                ++finite;
                if(endings.insert(key).second) {
                    std::cout<<"finite labels";
                    for(int x:key) std::cout<<" "<<x;
                    std::cout<<" marks 0";
                    for(int y:result.positive_marks) std::cout<<" "<<y;
                    std::cout<<"\n";
                }
            }
        }
    }
    std::cout<<"grid_triples "<<triples<<"\nprimitive "<<primitive
      <<"\ninternal "<<internal<<"\nfinite_bases "<<finite_bases
      <<"\nlargest_base_failure "<<largest_base_failure
      <<"\nquadruples_with_designated_triple "<<trials
      <<"\noutside_label_before_smallest "<<before_smallest
      <<"\nfailed "<<fails<<"\nfinite "<<finite
      <<"\ndistinct_finite_quadruples "<<endings.size()
      <<"\nmax_scaled_first_failure "<<last_failure<<"\n";
}
