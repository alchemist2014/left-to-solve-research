// Exact two-stage road pilot. Load a previously verified all-pairs replacement
// index. The common plan is fixed, not reoptimized here. On demand the service
// answers additional interval checks for that trip only.
#include "experiments/shared_audit/index.hpp"
#include <array>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <set>
using namespace replay;
using Report=std::array<int,3>;
struct Pending {
    Cm score;
    int price,u,arc,parent;
    bool operator<(const Pending& y)const{
        return std::tie(score,price,u,arc,parent)>std::tie(y.score,y.price,y.u,y.arc,y.parent);
    }
};
struct Trace {int arc,parent;};
struct Tier {
    Cm threshold;
    int i,n;
};
struct Point {
    int budget;
    Cm length;
    std::vector<Report> add;
    std::vector<int> route;
};

class Extra {
    const Index& g;
    std::vector<bool> paid;
    std::vector<std::vector<int>> out;
    std::vector<std::vector<Tier>> tiers;
    std::vector<int> best;
    std::vector<Cm> loss;
    std::vector<Trace> trace;
    std::vector<Pending> wait;
    Cm direct=0;
    const Target* target=nullptr;
    int t=0;

    // Charge for a greedy covering of the unpaid late positions. Sweep from
    // exit towards entry so extending the late suffix never changes earlier
    // charge increments. Include intervening covered positions in lengths.
    void prepare(int a,Cm span) {
        const Arc& arc=g.arcs[a];
        const auto& e=g.chains[arc.road];
        auto& items=tiers[a]; items.clear();
        Cm available=-1;
        for (int k=int(e.positions.size()); k>0; --k) {
            int i=arc.tail==e.u?k-1:int(e.positions.size())-k;
            const auto& p=e.positions[i];
            if (available>=0) available-=p.length;
            if (paid[p.id]) continue;
            if(available<0) {
                Cm z=arc.backtrack[k-1];
                items.push_back({z<0?MAX_CM*8:2*z,i,1});
                available=span-p.length;
            } else {
                auto& x=items.back();
                if (i<x.i) x.n+=x.i-i,x.i=i;
                else x.n=i-x.i+1;
            }
        }
    }

    int charge(int a,Cm time) const {
        const auto& arc=g.arcs[a]; const auto& group=tiers[a];
        if(loss[arc.road]<0||group.empty())return 0;
        Cm recovery=target->clear[arc.tail];
        if(target->first[arc.tail]==arc.road) {
            if(target->extra[arc.tail]<0)return int(group.size());
            recovery+=target->extra[arc.tail];
        }
        Cm value=2*(direct+loss[arc.road])-time-recovery;
        if(value>=group[0].threshold)return 0;
        if(value<group.back().threshold)return int(group.size());
        auto limit=std::lower_bound(group.begin(),group.end(),value,
                        [](const Tier& x,Cm y){return x.threshold>y;});
        return int(limit-group.begin());
    }

    Point recover(Pending x,int s) const {
        Point p{x.price,x.score,{},{}};
        int a=x.arc;
        while(a>=0) {
            p.route.push_back(a);
            auto prev=trace[x.parent];
            x.parent=prev.parent; a=prev.arc;
        }
        std::reverse(p.route.begin(),p.route.end());
        int u=s;
        Cm elapsed=0;
        for(auto& q:p.route){
            const auto& arc=g.arcs[q];
            check(u==arc.tail,"trace error");
            int n=charge(q,elapsed);
            for(int k=0;k<n;++k) {
                const auto& tier=tiers[q][k];
                p.add.push_back({arc.road,tier.i,tier.n});
            }
            u=arc.head;
            elapsed+=g.chains[arc.road].length;
            q=arc.road;
        }
        check(u==t&&elapsed==p.length&&int(p.add.size())==p.budget,"trace cost mismatch");
        return p;
    }

    void push(Pending x) {
        wait.push_back(x);
        std::push_heap(wait.begin(),wait.end());
    }

public:
    Cm visited=0,pops=0;
    Cm range=0;
    std::vector<Report> common;
    explicit Extra(const Index& input):g(input),paid(g.physical),out(g.n),tiers(g.arcs.size()),best(g.n),loss(g.m){
        for (int i=0;i<int(g.arcs.size());++i)out[g.arcs[i].tail].push_back(i);
    }

    void setup(std::istream& in) {
        Cm cap=number(in,-1,MAX_CM,"bad span");
        range=cap;
        common.clear();
        std::set<Report> distinct;
        if(cap<0)cap=MAX_CM;
        int n=integer(in,0,g.physical,"bad common list");
        std::fill(paid.begin(),paid.end(),false);
        for(int j=0;j<n;++j) {
            int e=integer(in,0,g.m-1,"chain");
            const auto& loc=g.chains[e].positions;
            int a=integer(in,0,int(loc.size())-1,"start");
            int r=integer(in,1,int(loc.size())-a,"range");
            common.push_back({e,a,r});
            check(distinct.insert(common.back()).second,"duplicate common check");
            Cm length=0;
            for(int k=a;k<a+r;++k) {
                length+=loc[k].length;
                paid[loc[k].id]=true;
            }
            check(r==1||length<=cap,"bad common span");
        }
        for(int i=0;i<int(g.arcs.size());++i)prepare(i,cap);
    }
    std::vector<Point> solve(int i,int j,int budget) {
        const int s=g.vertex[i]; t=g.vertex[j];
        target=&g.target[j];
        direct=target->clear[s];
        for(const auto& p:target->changes[i])loss[p.first]=p.second;
        std::vector<Point> result;
        trace.clear(); wait.clear();
        auto limit=budget+1;
        std::fill(best.begin(),best.end(),limit);
        push({direct,0,s,-1,-1});
        while(!wait.empty()){
            std::pop_heap(wait.begin(),wait.end());
            auto x=wait.back(); wait.pop_back();++pops;
            if(x.price>=limit||x.price>=best[x.u])continue;
            best[x.u]=x.price;
            if(x.u==t) {
                result.push_back(recover(x,s));
                limit=x.price;
                if(limit==0)break;
                continue;
            }
            ++visited;
            check(trace.size()<size_t(std::numeric_limits<int>::max()),"trace too long");
            int here=int(trace.size());
            trace.push_back({x.arc,x.parent});
            const auto elapsed=x.score-target->clear[x.u];
            for(int a:out[x.u]){
                const auto& arc=g.arcs[a];
                int v=arc.head;
                Cm tail=target->clear[v];
                if(tail<0||best[v]<=x.price)continue;
                Cm score=elapsed+g.chains[arc.road].length+tail;
                if(score>2*direct)continue;
                int q=x.price+charge(a,elapsed);
                if(q>=limit||q>=best[v])continue;
                push({score,q,v,a,here});
            }
        }
        for(const auto& p:target->changes[i])loss[p.first]=0;
        std::reverse(result.begin(),result.end());
        return result;
    }
};

static void write_json(const Index& index, int i, int j, Cm d,
                       const std::vector<Point>& points, bool show) {
    std::cout<<'['<<index.keys[i]<<','<<index.keys[j]<<','<<d<<",[";
    bool first=true;
    for(const auto& p:points) {
        if(!first)std::cout<<',';
        first=false;
        std::cout<<'['<<p.budget<<','<<p.length;
        if(show) {
            std::cout<<",[";
            for(size_t k=0;k<p.add.size();++k) {
                if(k)std::cout<<',';
                auto [e,l,n]=p.add[k];
                std::cout<<'['<<e<<','<<l<<','<<n<<']';
            }
            std::cout<<']';
        }
        if(show) {
            std::cout<<",[";
            for(size_t k=0;k<p.route.size();++k)std::cout<<(k?",":"")<<p.route[k];
            std::cout<<']';
        }
        std::cout<<']';
    }
    std::cout<<"]]\n";
}

// Send movements to a separate checker. Refuse a feasible archive if any
// claimed breakpoint differs, even when the endpoint values match.
static void check_table(const Index& g, int i, int j, Cm d, int budget,
                        const std::vector<Point>& curve) {
    check(g.site(std::cin)==i && g.site(std::cin)==j, "wrong pair order");
    check(number(std::cin,1,MAX_CM,"direct")==d, "wrong direct length");
    check(size_t(integer(std::cin,1,budget+1,"points"))==curve.size(), "wrong count");
    std::cout << g.keys[i] << ' ' << g.keys[j] << ' ' << d << ' ' << curve.size() << '\n';
    for (const auto& p : curve) {
        check(integer(std::cin,0,budget,"price")==p.budget &&
              number(std::cin,d,2*d,"length")==p.length, "changed point");
        std::cout << p.budget << ' ' << p.length;
        for (auto [e, a, n] : p.add) std::cout << ' ' << e << ' ' << a << ' ' << n;
        std::cout << ' ' << p.route.size();
        for (int e : p.route) std::cout << ' ' << e;
        std::cout << '\n';
    }
}

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    check(argc == 3, "usage: forward index score|show|prove");
    std::ifstream file(argv[1]);
    Index graph(file);
    const std::string mode = argv[2];
    check(mode == "score" || mode == "show" || mode == "prove", "unknown mode");
    int retained = 0;
    for (const auto& e : graph.chains) retained += int(e.positions.size());
    Extra solver(graph);
    solver.setup(std::cin);
    int budget = integer(std::cin, 0, retained, "budget");
    if (mode == "prove") {
        std::cout << solver.range << ' ' << solver.common.size() << '\n';
        for (auto [e, a, n] : solver.common) std::cout << e << ' ' << a << ' ' << n << '\n';
        std::cout << budget << '\n';
    }
    Cm count = 0;
    for (int j = 0; j < graph.sites; ++j) {
        for (int i = 0; i < graph.sites; ++i) {
            if (i == j) continue;
            auto curve = solver.solve(i, j, budget);
            count += Cm(curve.size());
            Cm d = graph.source[i][graph.vertex[j]];
            if (budget == retained)
                check(!curve.empty() && curve.back().length == d, "direct path unreachable");
            if (mode == "prove") check_table(graph, i, j, d, budget, curve);
            else write_json(graph, i, j, d, curve, mode == "show");
        }
    }
    std::string extra;
    check(!(std::cin >> extra) && std::cin.eof(), "extra input");
    check(bool(std::cout.flush()), "write failed");
    std::cerr << "points " << count << " labels " << solver.visited << " pops " << solver.pops << '\n';
} catch (const std::exception& x) {
    std::cerr << x.what() << '\n';
    return 1;
}
