// Finite down-sets for cap three. Requires C++20 and enabled assertions.
// Every coordinate list and every range is fixed in main, not input data.
// A contradiction here uses only the explicitly listed finite constraints.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#ifdef NDEBUG
#error "Keep assertions enabled"
#endif

using Pair = std::array<int,2>;
using U64 = std::uint64_t;

struct Point {
    int code;
    // The support size counts nonzero coordinates.
    int support;
    // Elementary coordinates are zero or compulsory atoms.
    bool elementary;
    // True if the coefficient must differ from one.
    bool constrained;
    std::array<int,4> order;
};

struct Check {
    std::vector<Point> pts;
    std::vector<int> at, value, chosen, trail, pending, queued, count, possible, order;
    std::vector<std::vector<Pair>> pairs;
    std::vector<std::vector<int>> partners;
    bool contradiction=false;
    U64 calls=0;

    void add_target(int k) {
        if (k>=0 && pts[k].constrained && !queued[k]) {
            queued[k]=1;
            pending.push_back(k);
        }
    }

    // count[s] counts completed pairs. possible[k] counts pairs whose
    // endpoints have not been excluded. A diagonal counts once in both.
    void bind(int i,int take) {
        if (value[i]!=-1) {
            if (value[i]!=take) contradiction=true;
            return;
        }
        trail.push_back(i);
        if (take) {
            chosen.push_back(i);
            for (int j:chosen) {
                int s=pts[i].code+pts[j].code;
                int c=++count[s];
                if (c>3) contradiction=true;
                int k=at[s];
                if (k>=0 && (c==3 || possible[k]<=2)) add_target(k);
            }
        } else {
            for (int j:partners[i]) if (value[j]!=0) {
                int k=at[pts[i].code+pts[j].code];
                if (--possible[k]<=2) add_target(k);
            }
        }
        value[i]=take;
    }

    void rollback(std::size_t start) {
        for (int k:pending) queued[k]=0;
        pending.clear();
        while (trail.size()>start) {
            int i=trail.back(), b=value[i];
            trail.pop_back();
            value[i]=-1;
            if (b) {
                for (int j:chosen) --count[pts[i].code+pts[j].code];
                assert(chosen.back()==i);
                chosen.pop_back();
            } else {
                for (int j:partners[i]) if (value[j]!=0)
                    ++possible[at[pts[i].code+pts[j].code]];
            }
        }
        contradiction=false;
    }

    bool propagate() {
        while (!contradiction && !pending.empty()) {
            int k=pending.back();
            pending.pop_back();
            queued[k]=0;
            int c=count[pts[k].code], p=possible[k];
            assert(c<=p);
            if (c==1 && p==1) return false;
            if (c==p) continue;
            bool need=(c==1 && p==2);
            // With only one possible pair and none complete, that pair
            // must be absent. Three complete pairs forbid all further ones.
            if (!need && p!=1 && c!=3) continue;
            for (auto [i,j]:pairs[k]) {
                if (value[i]==0 || value[j]==0) continue;
                if (need) {
                    bind(i,1);
                    bind(j,1);
                } else {
                    if (value[i]<0 && (value[j]==1 || i==j)) bind(i,0);
                    if (value[j]<0 && value[i]==1) bind(j,0);
                }
            }
        }
        return !contradiction;
    }

    bool feasible(std::size_t next=0) {
        ++calls;
        if (!propagate()) return false;
        while (next<order.size() && value[order[next]]!=-1) ++next;
        if (next==order.size()) {
            for (const auto &p:pts) assert(!p.constrained || count[p.code]!=1);
            return true;
        }
        int i=order[next];
        auto start=trail.size();
        for (int b:{1,0}) {
            bind(i,b);
            if (feasible(next+1)) return true;
            rollback(start);
        }
        return false;
    }

    U64 exclude() {
        int n=static_cast<int>(pts.size());
        order.resize(n);
        std::iota(order.begin(),order.end(),0);
        std::stable_sort(order.begin(),order.end(),
            [&](int i,int j){return pts[i].order<pts[j].order;});
        int top=pts.back().code;
        at.assign(2*top+1,-1);
        count.assign(at.size(),0);
        value.assign(n,-1);
        queued.assign(n,0);
        possible.assign(n,0);
        partners.resize(n);
        pairs.resize(n);
        for (int i=0;i<n;++i) {
            assert(i==0 || pts[i-1].code<pts[i].code);
            at[pts[i].code]=i;
        }
        for (int i=0;i<n;++i) for (int j=0;j<=i;++j) {
            int k=at[pts[i].code+pts[j].code];
            if (k<0 || !pts[k].constrained) continue;
            pairs[k].push_back({i,j});
            ++possible[k];
            partners[i].push_back(j);
            if (j!=i) partners[j].push_back(i);
        }
        // On products of elementary positions, the compulsory marks
        // have support zero, one or two. Larger supports are forbidden.
        for (int i=0;i<n;++i) {
            if (pts[i].elementary) bind(i,pts[i].support<=2);
            add_target(i);
        }
        assert(!feasible());
        return calls;
    }
};

// A short interval with free axial singleton counts, a six-element set
// with one extra decomposition of three, and the long interval or the
// two virtual coordinates in the final denominator case.
struct Axis {
    std::vector<int> values;
    bool free;
};

Axis segment(int m,bool allow) {
    std::vector<int> values(m+1);
    std::iota(values.begin(),values.end(),0);
    return {values,allow};
}

Axis without_one(int m) {
    auto a=segment(m,false);
    a.values.erase(a.values.begin()+1);
    return a;
}

U64 product(const std::vector<Axis>& axes,bool last_case=false) {
    Check g;
    auto fill=[&](auto&& self,int i,int code,int mask,int nz,int peak,int degree,
                  bool base,bool required) -> void {
        if (i==static_cast<int>(axes.size())) {
            g.pts.push_back({code,nz,base,required || nz>1,
                             {peak,degree,nz,mask}});
            return;
        }
        const auto& a=axes[i];
        for (int x:a.values) {
            int wt=x/a.values[1];
            int key=last_case ? x : wt;
            self(self,i+1,code*(2*a.values.back()+1)+x,mask|((x>0)<<i),
                 nz+(x>0),std::max(peak,key),degree+key,base && wt<2,
                 required || (!a.free && wt>=2));
        }
    };
    fill(fill,0,0,0,0,0,0,true,false);
    return g.exclude();
}

U64 rational(int h,int s) {
    // D is a down-set in the additive monoid generated by 2h,3h,2s,3s.
    // 'peak' takes the maximum over ALL representations by i*h+j*s.
    constexpr int w=48;
    int limit=h*w+s*(h-1);
    std::vector<int> peak(limit+1,0);
    for (int i=0;i*h<=limit;++i) if (i!=1)
        for (int j=0;i*h+j*s<=limit;++j) if (j!=1) {
            int x=h*i+s*j;
            peak[x]=std::max({peak[x],i,j});
        }
    Check g;
    for (int x=0;x<=limit;++x) if ((!x || peak[x]) && peak[x]<=w) {
        bool base=x==0 || x==2*h || x==3*h || x==2*s || x==3*s;
        for (int f:{0,1}) {
            int nz=(x>0)+f;
            g.pts.push_back({3*x+f,nz,base,!base || nz>1,
                             {peak[x],x+f,nz,x}});
        }
    }
    return g.exclude();
}

int main() {
    Axis a=segment(3,true), c={{0,5,7,8,10,15},true}, l=segment(14,false);
    for (int r=0;r<=4;++r) {
        std::vector<Axis> axes(4-r,a);
        axes.insert(axes.end(),r,c);
        auto nodes=product(axes);
        std::cout<<"PASS four coordinates with "<<r<<" exceptional axes, visits "<<nodes<<std::endl;
    }
    for (int r=0;r<=2;++r) {
        std::vector<Axis> axes{l};
        axes.insert(axes.end(),2-r,a);
        axes.insert(axes.end(),r,c);
        auto nodes=product(axes);
        std::cout<<"PASS long interval with "<<r<<" exceptional axes, visits "<<nodes<<std::endl;
    }
    for (auto [a0,b0]:{Pair{16,16},Pair{48,9}}) {
        auto nodes=product({without_one(a0),without_one(b0),segment(1,false)},true);
        std::cout<<"PASS punctured intervals "<<a0<<","<<b0<<" with a layer, visits "<<nodes<<std::endl;
    }
    U64 nodes=0;
    int cases=0;
    for (int h=10;h<=16;++h) for (int s=h+1;s<=48;++s) if (std::gcd(h,s)==1) {
        nodes+=rational(h,s);
        ++cases;
    }
    std::cout<<"PASS "<<cases<<" remaining rational cases, visits "<<nodes<<std::endl;
}
