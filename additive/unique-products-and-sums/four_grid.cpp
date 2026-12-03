// Independent grid search. The first generator d is the common denominator.
// Enumerate all primitive normalized integer triples; no equation is solved
// for the generators. Future positive-pair sums are processed in sorted order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

bool small_multiple_in_monoid(int atom,int first,int second) {
    int common = std::gcd(first,second);
    for(int n=1;n<=10;n++) {
        int target=n*atom;
        if(target%common) continue;
        for(int y=0;y*second<=target;y++) if((target-y*second)%first==0) return true;
    }
    return false;
}

struct Outcome{int rejected_at;std::vector<int> marks;};
Outcome run(const std::vector<int>& singles) {
    std::map<int,int> pending;
    for(int s:singles) pending[s]=0;
    std::vector<int> marks;
    while(!pending.empty()){
        auto [s,count]=*pending.begin();pending.erase(pending.begin());
        bool unique=std::binary_search(singles.begin(),singles.end(),s);
        if(count>(unique?1:2)) return {s,marks};
        bool put=unique?count==0:count==1;
        if(put){
            for(int a:marks) pending[s+a]++;
            pending[2*s]++;
            marks.push_back(s);
        }
        if (s>1000000 || marks.size()>2000) throw std::runtime_error("unresolved branch");
    }
    return {0,marks};
}

int main(){
    int seed_checks=0,max_two_failure=0,two_finite=0;
    for(int q=1;q<10;q++)for(int a=q+1;a<=10;a++)if(std::gcd(q,a)==1){
        ++seed_checks;
        auto test=run({q,a});
        max_two_failure=std::max(max_two_failure,test.rejected_at);
        if(!test.rejected_at){++two_finite;if(test.marks!=std::vector<int>{1} || a!=2 || q!=1) return 1;}
    }
    std::uint64_t grid=0,primitive=0,small_n=0,all_relations=0,failed=0;
    int largest_event=0;
    std::vector<std::array<int,3>> survivors;
    std::vector<std::vector<int>> solutions;
    for(int d=1;d<=90;d++)for(int e=d+1;e<=10*d;e++)for(int f=e+1;f<=57*d;f++){
        ++grid;
        if(std::gcd(std::gcd(d,e),f)!=1)continue;
        ++primitive;
        if(!small_multiple_in_monoid(d,e,f))continue;
        ++small_n;
        if(!small_multiple_in_monoid(e,d,f) || !small_multiple_in_monoid(f,d,e))continue;
        ++all_relations;
        auto result=run({d,e,f});
        if(result.rejected_at){
            ++failed;
            largest_event=std::max(largest_event,result.rejected_at);
        }else{
            survivors.push_back({d,e,f});solutions.push_back(result.marks);
        }
    }
    std::cout<<"two_seed_triples_tested "<<seed_checks<<"\ntwo_seed_finite "<<two_finite
             <<"\nmax_two_seed_failure "<<max_two_failure<<"\ngrid "<<grid<<"\nprimitive "<<primitive
             <<"\nshort_relation_first "<<small_n<<"\nall_three_short_relations "<<all_relations
             <<"\ninconsistent "<<failed<<"\nmax_first_inconsistent_event "<<largest_event<<"\n";
    for(unsigned i=0;i<survivors.size();++i){
        auto c=survivors[i];
        std::cout<<"singleton_atoms "<<c[0]<<" "<<c[1]<<" "<<c[2]<<" marks 0";
        for(int a:solutions[i])std::cout<<" "<<a;
        std::cout<<"\n";
    }
}
