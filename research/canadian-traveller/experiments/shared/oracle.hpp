// One possible physical failure. The public report list is shared, while
// source feasibility, free local disclosures and the benchmark are trip-specific.
#pragma once
#include "../deadline_audit/audit.hpp"
#include <numeric>

namespace panel {
using audit::Dist;
using audit::Graph;
using audit::INF;
using audit::Trip;
using audit::require;
using Cut = std::vector<std::pair<int,int>>; // (directed arc, whole late suffix size)
using Limits = std::vector<int>;
constexpr auto ratio = audit::RATIOS[5]; // twice each feasible world's optimum

inline Limits covered(const Graph& graph, const std::vector<char>& paid) {
    Limits result(graph.arcs.size(),0);
    for (size_t i=0;i<graph.arcs.size();++i) {
        const auto& a=graph.arcs[i];
        const auto& e=graph.edges[a.edge];
        int n=int(e.ids.size());
        while (result[i]<n) {
            int k=a.from==e.u?n-1-result[i]:result[i];
            if (!paid.at(e.ids[k])) break;
            ++result[i];
        }
    }
    return result;
}

// Positive lengths and a nondecreasing number of late positions as the
// prefix grows permit one earliest label per junction. The reverse clear
// distance is a consistent potential, even for parallel arcs and ties.
class Oracle {
    const Trip &p;
    const Graph &g;
    const Dist bound;
    std::vector<Dist> d;
    std::vector<int> via,touched;
    using Key=std::pair<Dist,int>;
    std::vector<Key> heap;
    std::greater<Key> later;
    Limits relaxed;

    int width(int a) const {
        return int(g.edges[g.arcs[a].edge].ids.size());
    }
    int fee(int a,Dist elapsed) const {
        return p.fee(a,elapsed,ratio,bound);
    }
    void update(int x,Dist value,int a) {
        if(d[x]==INF) touched.push_back(x);
        d[x]=value;
        via[x]=a;
        heap.emplace_back(value+p.target.clear[x],x);
        std::push_heap(heap.begin(),heap.end(),later);
    }

    // Reverse deadlines. With z terminal positions granted, only the last
    // ungranted position can bind. A negative deadline blocks all departures.
    std::vector<Dist> latest;
    std::vector<int> found;
    std::vector<Key> back;
    bool from_source=true;
    Dist deadline(int a,int z) const {
        const auto& arc=g.arcs[a];
        Dist opt=p.deleted[arc.edge];
        int w=width(a);
        if(z>=w || opt==INF) return INF;
        int last=w-1-z;
        if(size_t(last)>=arc.turns.size() || p.target.recovery[a]==INF) return -1;
        return ratio.cap(opt)-2*arc.turns[last]-p.target.recovery[a];
    }
    void delay(int x,Dist value) {
        if(latest[x]<0) found.push_back(x);
        latest[x]=value;
        back.emplace_back(value,x);
        std::push_heap(back.begin(),back.end());
    }
    void begin_forward() {
        for(int u:touched) d[u]=INF;
        touched.clear();
        heap.clear();
        update(p.s,0,-1);
    }
    bool meet(const Limits& limit,bool forward) {
        require(limit.size()==g.arcs.size(),"bad allowance size");
        ++calls;
        for(int x:found) latest[x]=-1;
        found.clear();
        back.clear();
        delay(p.target.t,bound);
        if(forward) begin_forward();
        while(!back.empty()) {
            if(forward) {
                if(heap.empty()) {
                    from_source=true;
                    return false;
                }
                std::pop_heap(heap.begin(),heap.end(),later);
                auto [key,u]=heap.back();
                heap.pop_back();
                if(key==d[u]+p.target.clear[u]) {
                    ++settled;
                    for(int a:g.out[u]) {
                        const auto& arc=g.arcs[a];
                        Dist next=d[u]+arc.w;
                        int v=arc.to;
                        if(next>=d[v] || next+p.target.clear[v]>bound) continue;
                        if(limit[a]!=INT_MAX && fee(a,d[u])>limit[a]) continue;
                        if(next<=latest[v]) return true;
                        update(v,next,a);
                    }
                }
            }
            std::pop_heap(back.begin(),back.end());
            auto [stamp,v]=back.back();
            back.pop_back();
            if(stamp!=latest[v]) continue;
            ++settled;
            for(int a:g.in[v]) {
                const auto& arc=g.arcs[a];
                int u=arc.from;
                Dist next=stamp-arc.w;
                if(next<=latest[u]) continue;
                if(limit[a]!=INT_MAX) next=std::min(next,deadline(a,limit[a]));
                if(next<=latest[u]) continue;
                if(u==p.s || (forward && next>=d[u])) return true;
                delay(u,next);
            }
        }
        from_source=false;
        return false;
    }
    Cut reverse_frontier(const Limits& limit) const {
        // Every feasible path must cross from a prefix later than our latest
        // label to one no later than its label. Use the departure lower bound
        // latest[u]+1 in integer units, including zero when u has no label.
        Cut list;
        for(int v:found) for(int a:g.in[v]) {
            const auto& arc=g.arcs[a];
            if(latest[v]-arc.w<=latest[arc.from]) continue;
            int q=fee(a,latest[arc.from]+1);
            require(q>limit[a],"incomplete latest labels");
            list.emplace_back(a,q);
        }
        require(!list.empty(),"no reverse conflict");
        return list;
    }

    // A necessary disjunction. The first strict improvement over the completed
    // earliest labels needs the entire indicated suffix of its last arc.
    Cut frontier(const Limits& limit) const {
        Cut list;
        for(int u:touched) for(int a:g.out[u]) {
            const auto& e=g.arcs[a];
            Dist candidate=d[u]+e.w;
            if(candidate >= d[e.to] || candidate+p.target.clear[e.to]>bound) continue;
            int q=fee(a,d[u]);
            require(q>limit[a],"incomplete labels");
            list.emplace_back(a,q);
        }
        require(!list.empty(),"unreachable even with full knowledge");
        return list;
    }

    // Raise the thresholds, or liberate whole groups of arcs at once, if the
    // query remains infeasible. All oracle calls grant every constraint outside
    // the chosen set. A retained arc cannot be weakened by removing other arcs.
    void shrink(const Cut& list,size_t lo,size_t hi) {
        if(lo==hi) return;
        for(size_t j=lo;j<hi;++j) relaxed[list[j].first]=INT_MAX;
        if(!possible(relaxed)) return;
        for(size_t j=lo;j<hi;++j) relaxed[list[j].first]=list[j].second-1;
        if(hi==lo+1) {
            int a=list[lo].first;
            int low=relaxed[a], high=width(a);
            while(low+1<high) {
                int trial=low+(high-low)/2;
                relaxed[a]=trial;
                if(!possible(relaxed)) low=trial;
                else high=trial;
            }
            relaxed[a]=low;
            return;
        }
        size_t mid=lo+(hi-lo)/2;
        shrink(list,lo,mid);
        shrink(list,mid,hi);
    }

public:
    std::uint64_t calls=0,settled=0;
    explicit Oracle(const Trip& problem)
        : p(problem),g(p.graph),bound(ratio.cap(p.direct)),d(g.n,INF),
          via(g.n,-1),relaxed(g.arcs.size(),INT_MAX),latest(g.n,-1) {
        require(p.s!=p.target.t,"need distinct terminals");
    }

    bool possible(const Limits& limit) { return meet(limit,true); }
    bool reverse_check(const Limits& limit) { return meet(limit,false); }

    Dist route(const Limits& limit,std::vector<int>* path=nullptr) {
        require(limit.size()==g.arcs.size(),"incorrect coverage dimension");
        ++calls;
        begin_forward();
        if(path) path->clear();
        while(!heap.empty()) {
            std::pop_heap(heap.begin(),heap.end(),later);
            auto [key,u]=heap.back();
            heap.pop_back();
            if(key!=d[u]+p.target.clear[u]) continue;
            ++settled;
            if(u==p.target.t) {
                if(path) {
                    for(int x=u;x!=p.s;) {
                        const auto& a=g.arcs.at(via[x]);
                        path->push_back(a.edge);
                        x=a.from;
                    }
                    std::reverse(path->begin(),path->end());
                }
                return d[u];
            }
            for(int a:g.out[u]) {
                const auto& e=g.arcs[a];
                Dist next=d[u]+e.w;
                if(next>=d[e.to] || next+p.target.clear[e.to]>bound) continue;
                if(limit[a]!=INT_MAX && fee(a,d[u])>limit[a]) continue;
                update(e.to,next,a);
            }
        }
        return INF;
    }

    // Direct validity test, independent of the incumbent, generation order and
    // shrink procedure. Mutually inconsistent opposite limits may be granted.
    bool proves(const Cut& c) {
        Limits trial(g.arcs.size(),INT_MAX);
        require(!c.empty(),"empty clause");
        for(auto [a,q]:c) {
            require(a>=0 && size_t(a)<g.arcs.size() && trial[a]==INT_MAX,
                    "invalid or repeated arc");
            require(q>0 && q<=width(a),"invalid suffix length");
            trial[a]=q-1;
        }
        return route(trial)==INF;
    }

    Cut separate(const Limits& initial, bool reverse=false) {
        if(possible(initial)) return {};
        auto list=from_source?frontier(initial):reverse_frontier(initial);
        std::sort(list.begin(),list.end(),[&](auto a,auto b){
            auto label=[&](int u){return from_source?d[u]:latest[u];};
            Dist x=label(g.arcs[a.first].from), y=label(g.arcs[b.first].from);
            return x!=y ? x<y : a.first<b.first;
        });
        if(reverse) std::reverse(list.begin(),list.end());
        for(auto [a,q]:list) relaxed[a]=q-1;
        shrink(list,0,list.size());
        Cut out;
        for(auto [a,q]:list) {
            if(relaxed[a]==INT_MAX) continue;
            require(relaxed[a]>=q-1 && q>initial[a],"not separating");
            out.emplace_back(a,relaxed[a]+1);
            relaxed[a]=INT_MAX;
        }
        std::sort(out.begin(),out.end());
        require(proves(out),"invalid conflict");
        return out;
    }
};
} // namespace panel
