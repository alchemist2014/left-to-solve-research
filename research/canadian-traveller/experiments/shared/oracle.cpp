// Batch service for the shared-report study. Each command emits one JSON line.
// Read-only inputs. A failure stops the service and invalidates the run.
#include "price.hpp"
#include "../deadline_audit/io.hpp"
#include <memory>

using namespace audit;
using namespace panel;

static int number(int bound) {
    int x;
    require(bool(std::cin>>x) && x>=0 && x<=bound,"invalid argument");
    return x;
}

static void ints(const std::vector<int>& xs) {
    std::cout<<'[';
    for(size_t i=0;i<xs.size();++i) {
        if(i) std::cout<<',';
        std::cout<<xs[i];
    }
    std::cout<<']';
}

static void terms(const Cut& items) {
    std::cout<<'[';
    for(size_t i=0;i<items.size();++i) {
        if(i) std::cout<<',';
        std::cout<<'['<<items[i].first<<','<<items[i].second<<']';
    }
    std::cout<<']';
}

int main(int argc,char** argv) try {
    require(argc==2,"expected exported original map");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Dataset data(argv[1]);
    const Graph& g=data.graph;
    std::map<int,std::unique_ptr<Target>> targets;
    std::vector<char> paid(data.raw_m);
    Limits limits(g.arcs.size(),0);
    std::unique_ptr<Spare> spare;
    std::string command;
    std::uint64_t calls=0,settled=0;
    while(std::cin>>command) {
        if(command=="G") {
            Dist span;
            require(bool(std::cin>>span) && span>=-1,"missing span");
            auto cm=read_list<Dist>(std::cin,data.raw_m);
            for(auto& a:g.arcs) {
                Dist left=a.w;
                for(int id:g.edges[a.edge].ids) {
                    require(cm[id]>0 && cm[id]<=left,"bad raw length");
                    left-=cm[id];
                }
                require(!left,"chain length mismatch");
            }
            spare=std::make_unique<Spare>(g,cm,span==-1?INF:span);
            std::cout<<data.raw_m<<std::endl;
            continue;
        }
        if(command=="L") {
            require(bool(spare),"missing span table");
            std::fill(spare->locked.begin(),spare->locked.end(),0);
            int n=number(int(g.edges.size()));
            for(int j=0;j<n;++j) spare->locked[number(int(g.edges.size())-1)]=1;
            std::cout<<n<<std::endl;
            continue;
        }
        if(command=="P") {
            int count=number(data.raw_m);
            std::fill(paid.begin(),paid.end(),0);
            for(int i=0;i<count;++i) {
                int id=number(data.raw_m-1);
                require(!paid[id],"repeated physical ID");
                paid[id]=1;
            }
            limits=covered(g,paid);
            std::cout<<count<<std::endl;
            continue;
        }
        int s=number(INT_MAX),t=number(INT_MAX);
        require(s!=t && data.site.count(s) && data.site.count(t),"bad demand");
        auto& ptr=targets[t];
        if(!ptr) ptr=std::make_unique<Target>(g,data.site.at(t),data.terminals);
        Trip trip(*ptr,data.site.at(s));
        Oracle oracle(trip);
        if(command=="W" || command=="M") {
            bool lift=command=="M";
            require(!lift || bool(spare),"missing span table");
            Dist extra;
            require(bool(std::cin>>extra),"missing bias");
            int n=number(2*data.raw_m);
            std::vector<Toll> entries;
            for(int i=0;i<n;++i) {
                Toll x{};
                require(bool(std::cin>>x.arc>>x.need>>x.price),"invalid toll");
                entries.push_back(x);
            }
            std::vector<Toll> thin;
            auto plan=quote(trip,std::move(entries),extra,lift?spare.get():nullptr,
                            lift?&thin:nullptr);
            std::cout<<'['<<plan.cost<<','<<plan.length<<',';
            terms(plan.events);
            std::cout<<',';
            if(!lift) ints(plan.path);
            else {
                std::cout<<'[';
                for(size_t j=0;j<thin.size();++j) {
                    if(j) std::cout<<',';
                    auto x=thin[j];
                    std::cout<<'['<<x.arc<<','<<x.need<<','<<x.price<<']';
                }
                std::cout<<']';
            }
            std::cout<<']';
        } else if(command=="E") {
            std::vector<int> path;
            int n=number(g.n-1);
            for(int i=0;i<n;++i) path.push_back(number(int(g.edges.size())-1));
            auto valid=trip.evaluate(path,ratio);
            int u=trip.s;
            Dist time=0;
            Cut body;
            for(int e:path) {
                int a=g.departure(u,e);
                int q=trip.fee(a,time,ratio,2*trip.direct);
                if(q) body.emplace_back(a,q);
                time+=g.arcs[a].w;
                u=g.arcs[a].to;
            }
            require(time==valid.length,"walk inconsistency");
            terms(body);
        } else if(command=="F" || command=="B") {
            std::vector<int> path;
            Dist length;
            if(command=="F") length=oracle.route(limits,&path);
            else {
                int n=number(g.n-1);
                for(int i=0;i<n;++i) path.push_back(number(int(g.edges.size())-1));
                length=0;
            }
            if(length!=INF) {
                auto eval=trip.evaluate(path,ratio);
                if(command=="F") {
                    require(eval.length==length,"wrong length");
                    for(int x:eval.queries) require(paid[x],"uncovered segment");
                } else {
                    length=eval.length;
                    path=std::move(eval.queries);
                }
            }
            std::cout<<'['<<trip.direct<<','<<(length==INF?-1:length)<<',';
            ints(path);
            std::cout<<']';
        } else if(command=="T") {
            Cut cut;
            int n=number(int(g.arcs.size()));
            for(int i=0;i<n;++i) {
                int a=number(int(g.arcs.size())-1);
                cut.emplace_back(a,number(data.raw_m));
            }
            std::cout<<oracle.proves(cut);
        } else {
            require(command=="C" || command=="R","bad command");
            auto cut=oracle.separate(limits,command=="R");
            if(cut.empty()) std::cout<<"[]";
            else {
                std::cout<<'['<<s<<','<<t<<",[";
                for(size_t i=0;i<cut.size();++i) {
                    if(i) std::cout<<',';
                    std::cout<<'['<<cut[i].first<<','<<cut[i].second<<']';
                }
                std::cout<<"]]";
            }
        }
        calls+=oracle.calls;
        settled+=oracle.settled;
        std::cout<<std::endl;
    }
    require(std::cin.eof(),"bad service input");
    std::cerr<<calls<<" searches, "<<settled<<" junctions settled\n";
} catch(const std::exception &err) {
    std::cerr<<err.what()<<"\n";
    return 2;
}
