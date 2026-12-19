// Enumerate sorted real prefixes with at most two unordered representations
// per sum, allowing diagonals. At most K singleton targets up to the last
// mark count against the budget. First mark zero is implicit. Scale is free.
// All calculations in the closed cones are exact and checked for overflow.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include <charconv>
#include <string_view>
using namespace std;
using I=int64_t;
using J=__int128_t;
using Mask=__uint128_t;
constexpr int N=49;
constexpr I LIMIT=I(1)<<59;
using Marks=array<I,N>;
using Coordinates=array<int32_t,N>;
static int32_t bound(I t){
    if(t<0 || t>=(I(1)<<28)) throw overflow_error("ray coordinate");
    return int32_t(t);
}
struct Ray {
    Coordinates x{}; // x[0] is the last processed event, absent mark zero is implicit
    Mask zeros=0;
};
using Rays=vector<Ray>;
struct State{
    int n=2, k=2, constraints=1;
    array<int,N> start{};
};
struct Seed { State s; Rays rays; };
struct Search{
    int K;
    vector<Seed>* seeds=nullptr;
    int best=0,max_constraints=0,max_rays=0;
    I max_coord=0;
    uint64_t visits=0,splits=0,terminal=0,bad=0,freecnt=0,skipcnt=0;
    array<uint64_t,N> occ{},ends{};
    vector<I> witness;
    explicit Search(int cap): K(cap) {}
    static I small(J x){
        if(x<0||x>=LIMIT)throw overflow_error("large coordinate");
        return I(x);
    }
    static Mask bit(int i){
        if(i>=128) throw overflow_error("too many inequalities");
        return Mask(1)<<i;
    }
    static Ray intersect(const Ray &a,const Ray &b,I av,I bv,int n,Mask face){
        // Each eval has at most 29 bits and coordinates have at most 28.
        // The sum of the products is below 2^58.
        array<I,N> v;
        I g=0;
        for(int i=0;i<n;++i){
            v[i]=bv*a.x[i]+av*b.x[i];
            if(g!=1)g=gcd(g,v[i]);
        }
        if(!g)throw logic_error("null ray");
        Ray out;
        for(int i=0;i<n;++i)out.x[i]=bound(v[i]/g);
        out.zeros=face;
        return out;
    }
    static bool edge(const Rays &r,int i,int j){
        const Mask common=r[i].zeros&r[j].zeros;
        for(int k=0;k<int(r.size());++k)
            if(k!=i && k!=j && (r[k].zeros&common)==common)return false;
        return true;
    }
    static I eval(const State &s,const Ray &r,int j){
        return r.x[s.start[j]]+r.x[j];
    }
    bool valid(const Marks &x,int n){
        vector<I> sums;
        for(int j=1;j<n;++j){
            if(j>1 && x[j]<=x[j-1])return false;
            sums.push_back(x[j]);
            for(int i=1;i<=j;++i)sums.push_back(x[i]+x[j]);
        }
        sort(sums.begin(),sums.end());
        int singles=1; // zero
        for(int i=0;i<int(sums.size());){
            int j=i+1;
            while(j<int(sums.size())&&sums[j]==sums[i])++j;
            if(j-i>2)return false;
            if(j-i==1&&sums[i]<=x[n-1])++singles;
            i=j;
        }
        return singles<=K;
    }
    void record(const State &s,const Rays &r){
        ++occ[s.n];
        if(best>=s.n)return;
        Marks x{};
        for(const auto &a:r)for(int i=1;i<s.n;++i)x[i]=small(J(x[i])+a.x[i]);
        if(!valid(x,s.n)){
            // Avoid accidental equalities at a symmetric sample. Distinct
            // signatures stay distinct as further rays are added.
            x.fill(0);
            for(const auto &a:r){
                vector<pair<I,I>> values;
                for(int j=0;j<s.n;++j)for(int i=0;i<=j;++i){
                    I u=x[i]+x[j], v=(i?a.x[i]:0)+(j?a.x[j]:0);
                    values.emplace_back(u,v);
                }
                size_t m=values.size();
                vector<bool> veto(m*(m-1)/2+2);
                for(size_t j=1;j<m;++j)for(size_t i=0;i<j;++i){
                    auto [u,v]=values[i];
                    auto [p,q]=values[j];
                    if(v==q || (p-u)%(v-q))continue;
                    I t=(p-u)/(v-q);
                    if(t>0 && uint64_t(t)<veto.size())veto[size_t(t)]=true;
                }
                size_t t=1;
                while(veto.at(t))++t;
                for(int i=1;i<s.n;++i)x[i]=small(J(x[i])+J(t)*a.x[i]);
            }
            if(!valid(x,s.n))throw logic_error("no witness for occupied cone");
        }
        I g=0;
        for(int i=1;i<s.n;++i)g=gcd(g,x[i]);
        witness.clear();
        for(int i=0;i<s.n;++i)witness.push_back(x[i]/g);
        best=s.n;

    }
    // A forced triple at any total is fatal. Equality on all rays is enough.
    static bool good(const State &s,const Rays &r){
        struct Pair{uint16_t i,j;};
        constexpr int T=2048;
        struct Store {Pair a,b; unsigned stamp=0;};
        static thread_local array<Store,T> table;
        static thread_local unsigned epoch;
        if(++epoch==0){for(auto &t:table)t.stamp=0; epoch=1;}
        auto same=[&](int i,int j,Pair p){
            for(const auto& a:r)
                if(a.x[i]+a.x[j]!=a.x[p.i]+a.x[p.j])return false;
            return true;
        };
        array<uint64_t,N> sig{};
        for(int i=1;i<s.n;++i){
            for(const auto& a:r)sig[i]=sig[i]*1000003ULL+uint64_t(a.x[i]);
        }
        for(int j=1;j<s.n;++j)for(int i=s.start[j];i<=j;++i){
            unsigned h=unsigned(((sig[i]+sig[j])*11400714819323198485ULL)>>(64-11));
            Pair cur{uint16_t(i),uint16_t(j)};
            for(;;h=(h+1)&(T-1)){
                auto &t=table[h];
                if(t.stamp!=epoch){t={cur,{0,0},epoch};break;}
                if(same(i,j,t.a)){
                    if(t.b.i)return false;
                    t.b=cur; break;
                }
            }
        }
        return true;
    }
    // Only a new sum can create a forced triple after an insertion.
    // The new sums are distinct. Map the sum of the rays (a strict
    // realization of the order) to indices, and check every candidate
    // equality on all rays. A miss cannot be an equality on the cone.
    static bool appended(const State &s,const Rays &r){
        const int m=s.n-1;
        constexpr int T=8192;
        array<I,N> x{};
        for(const auto &a:r)for(int i=1;i<=m;++i)x[i]+=a.x[i];
        if(x[m]>=T)return good(s,r);
        static thread_local array<unsigned,T>stamp;
        static thread_local array<int,T>pos;
        static thread_local unsigned epoch;
        if(++epoch==0){stamp.fill(0);epoch=1;}
        for(int i=1;i<m;++i){
            stamp[x[i]]=epoch;
            pos[x[i]]=i;
        }
        uint64_t seen=0;
        static_assert(N<=64);
        for(int j=m-1;j>=1 && 2*x[j]>=x[m]+x[1];--j){
            for(int i=j;i>=s.start[j];--i){
                I d=x[i]+x[j]-x[m];
                if(d<x[1])break;
                if(stamp[d]!=epoch)continue;
                int q=pos[d];
                bool same=true;
                for(const auto &a:r){
                    if(a.x[i]+a.x[j]!=a.x[m]+a.x[q]){same=false;break;}
                }
                if(!same)continue;
                auto bit=uint64_t(1)<<q;
                if(seen&bit)return false;
                seen|=bit;
            }
        }
        return true;
    }
    void add_free(State s,const Rays&r,int next){
        if(s.n>=N-1)throw overflow_error("length");
        ++freecnt;
        Rays v; v.reserve(2*r.size()+1);
        Mask left=bit(s.constraints++);
        Mask right=next?bit(s.constraints++):0;
        bool live=false;
        for(auto &a:r){
            I lo=a.x[0],hi=next?eval(s,a,next):lo;
            if(hi<lo)throw logic_error("order");
            v.push_back(a);
            v.back().x[s.n]=lo;
            v.back().zeros|=left;
            if(hi==lo)v.back().zeros|=right;
            else{
                live=true;
                v.push_back(a);
                v.back().x[0]=v.back().x[s.n]=bound(hi);
                v.back().zeros|=right;
            }
        }
        if(!next){
            live=true;
            v.emplace_back();
            v.back().x[0]=v.back().x[s.n]=1;
            v.back().zeros=left-1;
        }
        if(!live) throw logic_error("empty gap");
        s.start[s.n++]=1; ++s.k;
        record(s,v);
        visit(s,v);
    }
    void resolve(State s,Rays&r,int first,int second){
        if(s.k<K)add_free(s,r,first);
        if(!first){++terminal; ++ends[s.k]; return;}
        Rays& v=r;
        for(auto &a:v)a.x[0]=bound(eval(s,a,first));
        ++s.start[first];
        if(second){++s.start[second]; visit(s,v); return;}
        if(s.k<K){
            State t=s; ++t.k; ++skipcnt;
            Rays skipped=v;
            visit(t,skipped);
        }
        if(s.n>=N-1)throw overflow_error("length");
        for(auto&a:v)a.x[s.n]=a.x[0];
        s.start[s.n++]=1;
        if(!appended(s,v)){++bad;return;}
        record(s,v);
        visit(s,v);
    }
    void choose(State s,Rays&r,int start,int first,int second){
        for(int j=start;j<s.n;++j){
            if(s.start[j]>j)continue;
            if(!first){first=j;continue;}
            if(s.start[j]>=s.start[first])continue;
            bool less=false,greater=false;
            for(auto&a:r){
                I z=eval(s,a,j)-eval(s,a,first);
                less|=z<0; greater|=z>0;
            }
            if(less && greater){
                ++splits;
                Mask f=bit(s.constraints++);
                Rays lo,hi,eq;
                for(int i=0;i<int(r.size());++i){
                    I x=eval(s,r[i],j)-eval(s,r[i],first);
                    if(!x){
                        eq.push_back(r[i]); eq.back().zeros|=f;
                    }else if(x<0){
                        lo.push_back(r[i]);
                        for(int k=0;k<int(r.size());++k){
                            I y=eval(s,r[k],j)-eval(s,r[k],first);
                            if(y>0 && edge(r,i,k))
                                eq.push_back(intersect(r[i],r[k],-x,y,s.n,(r[i].zeros&r[k].zeros)|f));
                        }
                    }else hi.push_back(r[i]);
                }
                if(eq.empty())throw logic_error("missing cut");
                lo.insert(lo.end(),eq.begin(),eq.end());
                hi.insert(hi.end(),eq.begin(),eq.end());
                choose(s,lo,j+1,j,0);
                choose(s,hi,j+1,first,second);
                if(!second && good(s,eq))choose(s,eq,j+1,first,j);
                else ++bad;
                return;
            }
            if(less){ first=j; second=0; }
            else if(!greater){
                if(second){++bad;return;}
                second=j;
            }
        }
        resolve(s,r,first,second);
    }
    void visit(const State&s,Rays&r){
        if(r.empty())throw logic_error("empty cone");
        if(seeds && s.k==5){
            seeds->push_back({s,r});
            return;
        }
        ++visits;
        max_constraints=max(max_constraints,s.constraints);
        max_rays=max(max_rays,int(r.size()));
        for(auto&a:r)max_coord=max(max_coord,I(a.x[0]));
        choose(s,r,1,0,0);
    }
    void run(int part,int parts){
        vector<Seed> roots;
        if(K>=5)seeds=&roots;
        State s; s.start[1]=1;
        Rays r(1); r[0].x[0]=r[0].x[1]=1;
        record(s,r);
        visit(s,r);
        seeds=nullptr;
        // Skeleton through the first visit at cost 5 (exclusive) counts
        // only in part zero. The calls reaching cost five were suspended
        // at their entries and now run in disjoint index classes.
        if(part!=0) *this=Search(K);
        int jobs=0;
        for(size_t i=part;i<roots.size();i+=parts){
            visit(roots[i].s,roots[i].rays);
            ++jobs;
        }
        for(int i=best+1;i<N;++i)if(occ[i])throw logic_error("missed length");
        cout<<"{\"K\":"<<K<<",\"part\":"<<part<<",\"parts\":"<<parts
            <<",\"roots\":"<<roots.size()<<",\"jobs\":"<<jobs
            <<",\"visits\":"<<visits<<",\"splits\":"<<splits
            <<",\"terminal\":"<<terminal<<",\"prunes\":"<<bad
            <<",\"free\":"<<freecnt<<",\"skip\":"<<skipcnt
            <<",\"max_constraints\":"<<max_constraints
            <<",\"max_rays\":"<<max_rays<<",\"max_coord\":"<<max_coord
            <<",\"max\":"<<best<<",\"witness\":[";
        for(size_t j=0;j<witness.size();++j)cout<<(j?",":"")<<witness[j];
        cout<<"],\"prefixes\":[";
        for(int i=0;i<=best;++i)cout<<(i?",":"")<<occ[i];
        cout<<"],\"closed\":[";
        for(int k=0;k<=K;++k)cout<<(k?",":"")<<ends[k];
        cout<<"]}\n";
    }
};
static int number(string_view s,int a,int b){
    int x;
    auto [p,e]=from_chars(s.begin(),s.end(),x);
    if(e!=errc{}||p!=s.end()||x<a||x>b)throw invalid_argument("argument range");
    return x;
}
int main(int argc,char**argv)try{
    if(argc!=2 && argc!=4)throw invalid_argument("usage: cones K [part parts]");
    int k=number(argv[1],2,12);
    int parts=argc==4?number(argv[3],1,k<5?1:4096):1;
    int part=argc==4?number(argv[2],0,parts-1):0;
    Search s(k); s.run(part,parts);
}catch(const exception &e){
    cerr<<"Search incomplete: "<<e.what()<<"\n";
    return 2;
}
