// Verify both a common baseline archive and every staged upgrade. Recompute
// all affected shortest distances and validate each extra physical coverage.
#include "experiments/interval_audit/map.hpp"
#include <set>
#include <tuple>
using namespace audit;
using interval_audit::validate_map;
using interval_audit::twice;
constexpr int CAP=25000;

template<class T> T read(T minimum,T maximum) {
    T x; require(bool(std::cin>>x)&&minimum<=x&&x<=maximum,"bad value");return x;
}

struct Stage {
    int b,H;
    std::vector<bool> paid;
    int cases=0,requested=0;
};

int main(int argc,char**argv) try{
    require(argc==4,"expected map, vertices, raw");
    std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
    const Dataset data(argv[1]);
    const Graph& g=data.graph;
    const auto cm=validate_map(data,argv[2],argv[3]);
    interval_audit::Pricing table(g,cm,CAP);
    int n=read<int>(1,100);
    std::vector<Stage> plans;
    auto mark=[&](std::vector<bool>& paid,int count) {
        std::set<std::tuple<int,int,int>> distinct;
        for(int j=0;j<count;++j) {
            int e=read<int>(0,int(g.edges.size())-1);
            const auto& ids=g.edges[e].ids;
            int start=read<int>(0,int(ids.size())-1);
            int num=read<int>(1,int(ids.size())-start);
            require(distinct.emplace(e,start,num).second,"duplicate report");
            Dist total=0;
            for(int k=start;k<start+num;++k) {
                total+=cm[ids[k]];
                paid[ids[k]]=true;
            }
            require(num==1||total<=CAP,"report over cap");
        }
    };
    std::set<int> budgets;
    for(int i=0;i<n;++i) {
        int b=read<int>(0,10000),h=read<int>(0,g.segments);
        require(budgets.insert(b).second,"duplicate budget");
        Stage plan{b,h,std::vector<bool>(data.raw_m)};
        mark(plan.paid,h);
        plans.push_back(std::move(plan));
    }
    int trips=0,overrides=0,maximum=0;
    for(auto [t,x]:data.site) {
        Target target(g,x,data.terminals);
        for(auto [s,y]:data.site) {
            if(s==t)continue;
            require(s==read<int>(0,INT_MAX)&&t==read<int>(0,INT_MAX),"wrong baseline");
            Trip trip(target,y);
            int nominal=read<int>(0,g.segments);
            auto base=read_list<int>(std::cin,read<int>(1,g.n-1));
            auto initial=interval_audit::replay(trip,table,base);
            require(initial.checks==nominal,"incorrect nominal allowance");
            ++trips;
            maximum=std::max(maximum,nominal);
            for(auto& p:plans) {
                if(nominal<=p.b)continue;
                require(p.b==read<int>(0,10000)&&s==read<int>(0,INT_MAX)&&
                        t==read<int>(0,INT_MAX),"wrong override");
                require(trip.direct==read<Dist>(1,g.total),"wrong reference");
                Dist expected=read<Dist>(1,2*trip.direct);
                auto covered=p.paid;
                int extra=read<int>(0,p.b);
                mark(covered,extra);
                auto path=read_list<int>(std::cin,read<int>(1,g.n-1));
                auto cost=trip.evaluate(path,twice);
                require(cost.length==expected,"wrong clear cost");
                for(int id:cost.queries)require(covered[id],"unreported late step");
                ++p.cases;
                p.requested+=extra;
                ++overrides;
            }
        }
    }
    end_of_input(std::cin);
    std::cout<<"{\"trips\":"<<trips<<",\"maximum\":"<<maximum<<",\"overrides\":"<<overrides<<",\"plans\":[";
    bool first=true;
    for(auto& p:plans){
        if(!first)std::cout<<',';
        std::cout<<'['<<p.b<<','<<p.H<<','<<p.cases<<','<<p.requested<<']';
        first=false;
    }
    std::cout<<"]}\n";
}catch(const std::exception& error){
    std::cerr<<error.what()<<"\n";return 1;
}
