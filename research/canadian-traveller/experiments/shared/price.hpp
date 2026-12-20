// Integer separation for the path relaxation. Each toll asks whether
// a specified directed suffix is required by the chosen clear route.
#pragma once
#include "oracle.hpp"

namespace panel {
struct Toll {
    int arc,need;
    Dist price;
};

struct Quote {
    Dist cost=INF,length=INF;
    std::vector<int> path;
    Cut events;
};

// During discovery allow an optimistic claim on every currently unpriced
// chain. These extra prices are compressed before sharing the budget between
// trips. No extra price is trusted by the independent certificate checker.
struct Spare {
    const Graph& graph;
    std::vector<std::vector<int>> ticket;
    std::vector<char> locked;
    Spare(const Graph& g,const std::vector<Dist>& cm,Dist span)
        : graph(g),ticket(g.arcs.size()),locked(g.edges.size()) {
        require(span>=0,"negative span");
        for(size_t a=0;a<g.arcs.size();++a) {
            const auto& arc=g.arcs[a];
            const auto& e=g.edges[arc.edge];
            Dist used=0;
            int cost=0;
            ticket[a].push_back(0);
            for(size_t j=0;j<e.ids.size();++j) {
                auto k=arc.from==e.u?e.ids.size()-j-1:j;
                auto length=cm.at(e.ids[k]);
                require(length>0 && length<=INF,"invalid unit length");
                if(!j || used+length>span) ++cost, used=0;
                used+=length;
                ticket[a].push_back(cost);
            }
        }
    }
    int count(int a,int q) const {
        return !q || locked[graph.arcs[a].edge]?0:ticket[a][q];
    }
};

struct Trace {
    // Labels are ordered by increasing time, then strictly decreasing cost.
    using Label=std::pair<Dist,Dist>;
    std::vector<std::vector<Label>> log;
    std::vector<int> reached;
    explicit Trace(int n):log(n) {}
    void add(int u,Dist elapsed,Dist cost) {
        if(log[u].empty()) reached.push_back(u);
        log[u].emplace_back(elapsed,cost);
    }

    // f_v(d) is the least cost to v by time d, clipped at the goal price.
    // Keep just enough on each arc to pay every positive increment of f.
    // Checking the breakpoints of the tail suffices, because a later arrival
    // until the next break can only lower f at the head and increase q.
    std::vector<Toll> compress(const Trip& p,Dist goal) const {
        std::vector<Toll> out;
        if(goal==0) return out;
        const auto& g=p.graph;
        auto cap=2*p.direct;
        for(int u:reached) for(int a:g.out[u]) {
            const auto& arc=g.arcs[a];
            const auto& after=log[arc.to];
            size_t j=0;
            Dist prev=0;
            for(auto [elapsed,cost]:log[u]) {
                if(cost>=goal) continue;
                auto next=elapsed+arc.w;
                if(next+p.target.clear[arc.to]>cap) break;
                while(j<after.size() && after[j].first<=next) ++j;
                Dist head=j?std::min(goal,after[j-1].second):goal;
                Dist need=head-cost;
                if(need<=prev) continue;
                int q=p.fee(a,elapsed,ratio,cap);
                require(q>0,"free potential increment");
                if(!out.empty() && out.back().arc==a && out.back().need==q)
                    out.back().price+=need-prev;
                else out.push_back({a,q,need-prev});
                prev=need;
            }
        }
        return out;
    }
};

inline Quote quote(const Trip& p, std::vector<Toll> charges, Dist extra=0,
                   const Spare* spare=nullptr,std::vector<Toll>* thin=nullptr) {
    const auto& g=p.graph;
    require(extra>=0 && extra<=INF/8/std::max(1,g.segments),"regularizer range");
    std::sort(charges.begin(),charges.end(),[](Toll a,Toll b){
        return std::tie(a.arc,a.need)<std::tie(b.arc,b.need);
    });
    Dist total=0;
    std::vector<int> begin(g.arcs.size(),-1);
    for(int i=0;i<int(charges.size());++i) {
        auto& x=charges[i];
        require(x.arc>=0 && size_t(x.arc)<g.arcs.size() && x.need>=1 &&
                size_t(x.need)<=g.edges[g.arcs[x.arc].edge].ids.size(),"invalid event");
        require(x.price>0 && x.price<=INF/8-total,"toll range");
        total+=x.price;
        if(i==0 || x.arc!=charges[i-1].arc) begin[x.arc]=i;
        else {
            require(x.need>charges[i-1].need,"duplicate event");
            x.price+=charges[i-1].price;
        }
    }

    Dist cap=2*p.direct;
    auto price=[&](int a,Dist d) -> Dist {
        if(extra==0 && begin[a]==-1) return 0;
        int k=p.fee(a,d,ratio,cap);
        Dist fee=0;
        for(int j=begin[a];j>=0 && size_t(j)<charges.size() &&
                charges[j].arc==a && charges[j].need<=k;++j)
            fee=charges[j].price;
        return extra*(spare?spare->count(a,k):k)+fee;
    };
    // Time first, using a consistent potential. A settled label expands
    // only if strictly cheaper than all prior arrivals at the same vertex.
    // This prevents repeated vertices, even when every toll is zero.
    struct Record { size_t previous; int arc; };
    using Step=std::tuple<Dist,Dist,int,size_t,int>;
    std::priority_queue<Step,std::vector<Step>,std::greater<Step>> queue;
    std::vector<Dist> best(g.n,INF);
    std::vector<Record> records;
    constexpr size_t nil=std::numeric_limits<size_t>::max();
    queue.emplace(p.direct,0,p.s,nil,-1);
    size_t last=nil;
    Quote answer;
    Trace labels(thin?g.n:0);
    while(!queue.empty()) {
        auto [estimate,cost,u,prev,a]=queue.top();
        queue.pop();
        if(cost>=answer.cost || cost>=best[u]) continue;
        best[u]=cost;
        if(thin) labels.add(u,estimate-p.target.clear[u],cost);
        size_t id=records.size();
        records.push_back({prev,a});
        if(u==p.target.t) {
            last=id;
            answer.cost=cost;
            answer.length=estimate;
            if(!cost) break;
            continue;
        }
        const Dist elapsed=estimate-p.target.clear[u];
        for(int j:g.out[u]) {
            const auto& edge=g.arcs[j];
            Dist next=elapsed+edge.w+p.target.clear[edge.to];
            if(next>cap || cost>=best[edge.to]) continue;
            Dist due=cost+price(j,elapsed);
            if(due>=best[edge.to] || due>=answer.cost) continue;
            queue.emplace(next,due,edge.to,id,j);
        }
    }
    require(last!=nil,"no purchase option");
    for(size_t id=last;records[id].arc!=-1;id=records[id].previous)
        answer.path.push_back(g.arcs[records[id].arc].edge);
    std::reverse(answer.path.begin(),answer.path.end());
    Dist elapsed=0,actual=0;
    int x=p.s;
    for(int e:answer.path) {
        int a=g.departure(x,e);
        actual+=price(a,elapsed);
        int q=p.fee(a,elapsed,ratio,cap);
        if(q>0) answer.events.emplace_back(a,q);
        elapsed+=g.arcs[a].w;
        x=g.arcs[a].to;
    }
    require(x==p.target.t && elapsed==answer.length && actual==answer.cost,
            "price witness mismatch");
    if(thin) *thin=labels.compress(p,answer.cost);
    return answer;
}
} // namespace panel
