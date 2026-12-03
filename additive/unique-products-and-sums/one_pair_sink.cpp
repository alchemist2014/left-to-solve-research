// A two-label sink in the short-relation graph. Use exact rational coordinates
// and enumerate the first positive old mark whose status can change.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using V=std::vector<int>;
struct Outcome {int failure; V marks;};
Outcome run(V labels) {
    std::sort(labels.begin(),labels.end());
    std::map<int,int> events;
    for(int a:labels) events[a]=0;
    V marks;
    while(!events.empty()) {
        auto [a,r]=*events.begin();
        events.erase(events.begin());
        bool one=std::binary_search(labels.begin(),labels.end(),a);
        if(r>(one?1:2)) return {a,marks};
        if(r==(one?0:1)){
            for(int a0:marks) ++events[a+a0];
            ++events[2*a]; marks.push_back(a);
        }
        if(a>10000000 || marks.size()>2000) throw std::runtime_error("queue limit");
    }
    return {0,marks};
}
int main(int argc,char**argv) {
    // Positional arguments partition over the smaller primitive sink generator.
    int low=argc>1 ? std::atoi(argv[1]) : 1;
    int high=argc>2 ? std::atoi(argv[2]) : 9;
    uint64_t xs=0, proposed=0, checked=0, finite=0;
    int largest_failure=0, largest_input=0;
    std::set<std::array<int,4>> solved;
    for(int m=low;m<=high;++m) for(int n=m+1;n<=10;++n) if(std::gcd(m,n)==1) {
        auto old=run({m,n});
        int xmax=old.failure ? old.marks.back() : 14;
        for(int d=1;d<=100;++d) for(int A=1;A<=d*xmax;++A) {
            if(std::gcd(A,d)!=1 || A==m*d || A==n*d) continue;
            ++xs;
            auto triple=run({m*d,n*d,A});
            int cap;
            if (triple.failure) cap=triple.marks.back();
            else {
                // Three-label finite outcomes form an affine copy (with 0 the
                // minimum) of [0,2] or [0,3] by the earlier exact theorem.
                // If the fourth label y is bigger than twice the previous maximum
                // mark and 16 times the spacing, its first band has five
                // equally spaced marks. Both restrictions hold for y>16*spacing.
                int gap=triple.marks.front();
                for(unsigned i=0;i<triple.marks.size();++i)
                    if(triple.marks[i]!=(int)(i+1)*gap) return 2;
                if(triple.marks.size()!=2 && triple.marks.size()!=3) return 3;
                cap=16*gap;
            }
            if(cap<=A)continue;
            // Possible targets are forced positive marks. The larger new singleton
            // must change at least one of them in any failed branch.
            std::set<std::pair<int,int>> candidates;
            auto propose=[&](int numerator,int denominator) {
                int g=std::gcd(numerator,denominator);
                int p=numerator/g, q=denominator/g;
                if(std::lcm(q,d)>100 || p==m*q || p==n*q) return;
                candidates.emplace(p,q);
            };
            if(triple.failure) {
                // For s=i*y+j*x+h, h in <m,n>, enumerate h once per value.
                int bmax=cap/d;
                std::vector<bool> monetary(bmax+1,false);
                monetary[0]=true;
                for(int j=1;j<=bmax;++j)
                    monetary[j]=(j>=m && monetary[j-m]) || (j>=n && monetary[j-n]);
                V coins;
                for(int j=0;j<=bmax;++j) if(monetary[j]) coins.push_back(j);
                for(int s:triple.marks) if(s>A) {
                    for(int r=s;r>A;r-=A) {
                        for(int h:coins) {
                            int rem=r-d*h;
                            if(rem<=A) break;
                            for(int i=1;i*A<rem;++i) propose(rem,d*i);
                        }
                    }
                }
            }else{
                // Every larger transient's denominator after scaling by d
                // divides its short-relation diagonal coefficient, hence ≤10.
                for(int l=1;l<=10 && d*l<=100;++l)
                    for(int Y=A*l+1;Y<=cap*l;++Y)
                        propose(Y,d*l);
            }
            proposed+=candidates.size();
            for(auto [p,q]:candidates) {
                int e=std::lcm(d,q);
                int X=A*(e/d), Y=p*(e/q);
                // Compute available nonnegative integral RHS in the sink monoid.
                auto in_sink=[&](int v) {
                    if(v<0 || v%e) return false;
                    int h=v/e;
                    for(int j=0;j<m && j*n<=h;++j)
                        if((h-j*n)%m==0) return true;
                    return false;
                };
                // Need mutual access to the sink in the selected graph.
                int r1=0,r2=0;
                for(int i=1;i<=10 && r1!=3;++i)
                    for(int s=i*X;s>=0;s-=Y)
                        if(in_sink(s))r1|=(s>0?3:1);
                if(!r1) continue;
                for(int i=1;i<=10 && r2!=3;++i)
                    for(int s=i*Y;s>=0;s-=X)
                        if(in_sink(s))r2|=(s>0?3:1);
                if(!r2 || (r1==1 && r2==1)) continue;
                ++checked;
                std::array<int,4> labels{m*e,n*e,X,Y};
                std::sort(labels.begin(),labels.end());
                largest_input=std::max(largest_input,labels[3]);
                auto result=run(V(labels.begin(),labels.end()));
                if(result.failure) {largest_failure=std::max(largest_failure,result.failure);continue;}
                ++finite; solved.insert(labels);
            }
        }
        std::cerr<<"completed "<<m<<" "<<n<<" prefix "<<xs<<" candidates "<<proposed<<" checked "<<checked<<"\n";
    }
    std::cout<<"sink_min_range "<<low<<" "<<high<<"\n"
             <<"triple_prefixes "<<xs<<"\npossible_fourth_labels "<<proposed
             <<"\nqualifying_pair_labelings "<<checked<<"\nfinite_labelings "<<finite
             <<"\nlargest_primitive_input "<<largest_input
             <<"\nlargest_failure "<<largest_failure<<"\n";
    for(auto s:solved) {
        std::cout<<"labels";
        for(int x:s) std::cout<<" "<<x;
        std::cout<<" marks 0";
        for(int x:run(V(s.begin(),s.end())).marks)std::cout<<" "<<x;
        std::cout<<"\n";
    }
}
