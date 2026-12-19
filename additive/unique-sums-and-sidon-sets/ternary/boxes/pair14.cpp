// Standalone checks for the ray dichotomy and its three forbidden boxes.
// g++ -std=c++17 -O3 -Wall -Wextra pair14.cpp -o pair14
// nice -n 19 ./pair14
//
// A singleton mark is a mark whose only pair is itself plus zero. All
// positive singleton marks are prescribed. Nonmark singletons can only
// occur on the axis. A positive coordinate on the adjacent layer can
// never be a singleton. Unordered pairs include the diagonal.

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>

#ifdef NDEBUG
#error "Keep assertions enabled"
#endif

using U64 = std::uint64_t;

struct Event {
    int label;
    bool required;
    bool axis;
};

struct Search {
    std::vector<Event> events;
    std::vector<int> marks;
    std::vector<unsigned char> count;
    U64 nodes=0;
    int early_limit=14;

    // When early is positive it encodes the least positive mark. One
    // of its multiples from 2 through early_limit must be an omitted
    // singleton. Clear early once this requirement has been met.
    bool survives(int i, int spare, int early) {
        ++nodes;
        const int n=static_cast<int>(events.size());
        for (;i<n;++i) {
            auto [x,required,axis]=events[i];
            if (early && x>early_limit*early) return false;
            int c=count[x];
            if (required) {
                if (c) return false;
            } else {
                // If c=0 an insertion creates an unlisted singleton mark.
                // If c=3 an insertion exceeds the cap. Both force omission.
                if (c==0 || c==3) continue;
                if (c==2 && survives(i+1,spare,early)) return true;
                if (c==1 && axis && spare) {
                    int need=early;
                    if (early && x>=2*early && x%early==0) need=0;
                    if (survives(i+1,spare-1,need)) return true;
                }
            }
            // Include x. All new pair sums are distinct from one another.
            if (count[2*x]>=3) return false;
            for (int y:marks) if (count[x+y]>=3) return false;
            marks.push_back(x);
            for (int y:marks) ++count[x+y];
            bool ok=survives(i+1,spare,early);
            for (int y:marks) --count[x+y];
            marks.pop_back();
            return ok;
        }
        return early==0;
    }

    bool run(int spare=0,int early=0) {
        int top=0;
        for (Event e:events) top=std::max(top,e.label);
        count.assign(2*top+1,0);
        return survives(0,spare,early);
    }
};

U64 visits=0;

// Use 3x for the mark x on the axis and 3x+1 for x on the first
// positive layer. Terms at 3x+2 count pairs from that layer and are
// capped but need not satisfy any further restriction.
bool ray(const std::vector<int>& atoms, int last, bool layer,
         int spare=0, int early=0) {
    assert(!atoms.empty() && atoms.front()>0 && atoms.back()<=last);
    Search s;
    for (int x=0;x<=last;++x) {
        bool fixed=x==0 || std::find(atoms.begin(),atoms.end(),x)!=atoms.end();
        s.events.push_back({3*x,fixed,true});
        if (layer) s.events.push_back({3*x+1,x==0,false});
    }
    s.early_limit=early;
    bool open=s.run(spare,early ? 3*atoms.front() : 0);
    visits+=s.nodes;
    return open;
}

// First fourteen multiples of a are unique in the three-generator monoid
// exactly when none is representable by b,c. Cancel common copies of a.
bool short_relation(int a,int b,int c) {
    for (int k=1;k<=14;++k)
        for (int n=k*a;n>=0;n-=b)
            if (n%c==0) return true;
    return false;
}


void one_or_two() {
    assert(!ray({1},89,true,2,14));
    assert(!ray({1},77,true,1,14));
    std::cout<<"PASS one generator, visits "<<visits<<std::endl;
    // If p>14 and no free fourteen multiples, there must be a spare
    // unmarked singleton at kq, k<=14. If also q>=4 then k<=3 follows
    // from failure of the 3 by 3 alternative.
    int tested=0,lifted=0;
    for (int p=2;p<=77;++p) for (int q=1;q<p && q<=14;++q) {
        if (std::gcd(p,q)!=1) continue;
        if (q>12) continue; // The separate 12 by 12 check with one spare.
        ++tested;
        int early=p>14 ? (q>=4 ? 3 : 14) : 0;
        int last=std::max(180,96*q);
        if (ray({q,p},last,false,1,early)) {
            ++lifted;
            assert(!ray({q,p},last,true,1,early));
        }
    }
    assert(tested==533 && lifted==4);
    std::cout<<"PASS two generators, "<<tested<<" pairs, "<<lifted
             <<" layer checks, cumulative visits "<<visits<<std::endl;
}

// Uniqueness of the top corner implies uniqueness throughout the box.
bool free_box(int a,int b,int c) {
    int top=3*a+3*b;
    for (int i=0;i*a<=top;++i)
        for (int j=0;i*a+j*b<=top;++j)
            if ((i!=3 || j!=3) && (top-i*a-j*b)%c==0) return false;
    return true;
}

void three() {
    // In the proportional case with one short relation of length <=3,
    // the reduced first two generators have q<=3 and p<=14.
    int prefixes=0;
    for (int p=2;p<=14;++p) for (int q=1;q<=3 && q<p;++q) {
        if (std::gcd(p,q)!=1) continue;
        ++prefixes;
        if (ray({q,p},160,false)) assert(!ray({q,p},160,true));
    }
    assert(prefixes==27);
    std::cout<<"PASS "<<prefixes<<" two-generator prefixes through 160"<<std::endl;
    int tested=0,lifted=0;
    for (int c=3;c<=160;++c) {
        for (int b=2;b<c;++b) for (int a=1;a<b;++a) {
            if (std::gcd(a,std::gcd(b,c))!=1) continue;
            if (!short_relation(a,b,c) || !short_relation(b,c,a)
                || !short_relation(c,a,b)) continue;
            if (free_box(a,b,c)||free_box(b,c,a)||free_box(c,a,b)) continue;
            ++tested;
            int last=std::max(c,96*a);
            if (ray({a,b,c},last,false)) {
                ++lifted;
                assert(!ray({a,b,c},last,true));
            }
        }
    }
    assert(tested==13888 && lifted==29);
    std::cout<<"PASS three generators, "<<tested<<" triples, "
             <<lifted<<" layer checks, cumulative visits "<<visits<<std::endl;
}

// A rectangular box, with radix 2m+1 in each coordinate of length m.
// Order by largest coordinate, then degree, then lexicographically.
void box(const std::vector<int>& lengths,int spare) {
    using Key=std::tuple<int,int,int>;
    std::vector<Key> keys;
    int size=1;
    for (int m:lengths) size*=m+1;
    for (int i=0;i<size;++i) {
        int v=i,top=0,degree=0,label=0;
        for (int m:lengths) {
            int x=v%(m+1);
            top=std::max(top,x);
            degree+=x;
            label=label*(2*m+1)+x;
            v/=m+1;
        }
        keys.emplace_back(top,degree,label);
    }
    std::sort(keys.begin(),keys.end());
    Search s;
    for (auto [top,degree,label]:keys) s.events.push_back({label,degree<=1,true});
    assert(!s.run(spare));
    std::cout<<"PASS box";
    for (int m:lengths) std::cout<<" "<<m;
    std::cout<<" spare="<<spare<<" visits="<<s.nodes<<std::endl;
}

int main() {
    box({11,11},0);
    box({14,3,3},0);
    box({3,3,3,3},0);
    box({12,12},1);
    one_or_two();
    three();
}
