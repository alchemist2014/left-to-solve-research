// Independent proof by reversing the requested strict improvements from the
// target. Rebuild the map and all deleted distances without the forward index.
#include "experiments/interval_audit/map.hpp"
#include <set>

using namespace audit;
using interval_audit::validate_map;
using interval_audit::segment;
using interval_audit::twice;

struct SuffixCharge {
    // trigger[k] is the last tail whose failure on a late departure would
    // demand more than k new reports. For a charge plateau take the last
    // such position. It must be an unpaid segment.
    std::vector<Dist> trigger;
};

static SuffixCharge fees(const std::vector<Dist>& cm,const std::vector<bool>& paid,
                         const Graph& g, const Arc& a, Dist span) {
    const auto& e=g.edges[a.edge];
    int n=int(e.ids.size());
    std::vector<int> dp(n+1);
    SuffixCharge result;
    for(int i=n-1;i>=0;--i) {
        int raw=segment(e,a.from,i);
        dp[i]=dp[i+1];
        if(paid[raw])continue;
        dp[i]+=1;
        Dist weight=0;
        for(int j=i;j<n;++j){
            weight+=cm[segment(e,a.from,j)];
            if(j>i&&weight>span)break;
            dp[i]=std::min(dp[i],dp[j+1]+1);
        }
        require(dp[i]>=dp[i+1],"negative marginal");
        if(dp[i]>dp[i+1])
            result.trigger.push_back(i>=int(a.turns.size())?INF:a.turns[i]);
        require(dp[i]==int(result.trigger.size()),"price inconsistency");
    }
    return result;
}

struct Reverse {
    using Item=std::tuple<int,Dist,int>;
    const Graph& g;
    std::vector<std::vector<Dist>> source;
    std::vector<Dist> best;
    std::vector<SuffixCharge> toll;
    std::vector<int> touched;
    std::vector<Item> queue;
    int64_t states=0,decisions=0;

    Reverse(const Dataset& data,const std::vector<Dist>& lengths,
            const std::vector<bool>& paid,Dist span)
        :g(data.graph),best(g.n,-1) {
        for(const auto& a:g.arcs)toll.push_back(fees(lengths,paid,g,a,span));
        for(int start:data.terminals) {
            using Entry=std::pair<Dist,int>;
            std::priority_queue<Entry,std::vector<Entry>,std::greater<Entry>> heap;
            std::vector<Dist> d(g.n,INF);
            d[start]=0;
            heap.emplace(0,start);
            while(!heap.empty()){
                auto [dx,x]=heap.top();heap.pop();
                if(dx!=d[x])continue;
                for(int a:g.out[x]) {
                    const auto& edge=g.arcs[a];
                    Dist next=dx+edge.w;
                    int y=edge.to;
                    if(d[y]>next)d[y]=next,heap.emplace(next,y);
                }
            }
            source.push_back(std::move(d));
        }
    }
    void insert(int money,Dist delay,int u){
        queue.emplace_back(money,delay,u);
        std::push_heap(queue.begin(),queue.end());
    }
    // Each claimed point (r,L) must have no shorter completion at any
    // spend up to one less than the next point. Merge all of these tests.
    void lower(int i,const Trip& trip,const std::vector<Score>& curve,int B) {
        const auto& before=source.at(i);
        int t=trip.target.t;
        require(before[trip.s]==0&&before[t]==trip.direct,"distance mismatch");
        queue.clear();
        for(int x:touched)best[x]=-1;
        touched.clear();
        int limit=B;
        for(auto it=curve.rbegin();it!=curve.rend();++it) {
            auto [budget,length]=*it;
            if(length>trip.direct)insert(limit,length-1-trip.direct,t);
            limit=budget-1;
        }
        require(limit==-1,"missing zero price");
        while(!queue.empty()) {
            std::pop_heap(queue.begin(),queue.end());
            auto [money,slack,v]=queue.back();
            queue.pop_back();
            if(best[v]>=slack)continue;
            if(best[v]<0)touched.push_back(v);
            best[v]=slack;
            ++states;
            require(v!=trip.s,"a cheaper or shorter route exists");
            Dist date=before[v]+slack;
            for(int a:g.in[v]) {
                const auto& arc=g.arcs[a];
                int u=arc.from;
                Dist pre=before[u];
                if(pre==INF)continue;
                Dist time=date-arc.w;
                if(time-pre<=best[u])continue;
                ++decisions;
                Dist replacement=trip.deleted[arc.edge];
                const auto& jump=toll[a].trigger;
                if(replacement==INF||jump.empty()) {
                    insert(money,time-pre,u);continue;
                }
                Dist local=trip.target.recovery[a];
                Dist record=best[u];
                for(int charge=0;charge<=money;++charge) {
                    Dist when=time;
                    if(charge<int(jump.size())) {
                        Dist point=jump[charge];
                        if(point==INF||local==INF)continue;
                        when=std::min(when,2*replacement-local-2*point);
                    }
                    if(when-pre>record) {
                        record=when-pre;
                        insert(money-charge,record,u);
                    }
                    if(when==time)break;
                }
            }
        }
    }
};

template<class T> T fetch(T lo,T hi) {
    T value;require(bool(std::cin>>value)&&lo<=value&&value<=hi,"invalid input");
    return value;
}

int main(int argc,char**argv)try{
    require(argc==4,"usage: reverse map vertices original");
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    const Dataset data(argv[1]);
    const auto& g=data.graph;
    size_t position=0;
    for(const auto& site:data.site)
        require(data.terminals.at(position++)==site.second,"unsorted vertices");
    auto cm=validate_map(data,argv[2],argv[3]);
    Dist span=fetch<Dist>(-1,INF);
    if(span==-1)span=INF;
    std::vector<bool> fixed(data.raw_m);
    std::vector<int64_t> extra(data.raw_m,-1);
    auto mark=[&](int64_t p) {
        const auto& edge=g.edges[fetch<int>(0,int(g.edges.size())-1)];
        int lo=fetch<int>(0,int(edge.ids.size())-1);
        int n=fetch<int>(1,int(edge.ids.size())-lo);
        Dist used=0;
        for(int a=lo;a<lo+n;++a) {
            int id=edge.ids[a];
            used+=cm[id];
            if(p<0)fixed[id]=true;
            else extra[id]=p;
        }
        require(used<=span||n==1,"oversized interval");
    };
    int reports=fetch<int>(0,g.segments);
    for(int r=0;r<reports;++r)mark(-1);
    int B=fetch<int>(0,g.segments);
    Reverse verify(data,cm,fixed,span);
    int curves=0;
    int64_t index=0;
    int64_t uses=0,hits=0;
    for(auto [t,x]:data.site) {
        Target target(g,x,data.terminals);
        for(auto [s,y]:data.site) {
            if(s==t)continue;
            require(fetch<int>(0,INT_MAX)==s&&fetch<int>(0,INT_MAX)==t,"pair order");
            Trip trip(target,y);
            require(fetch<Dist>(1,INF)==trip.direct,"incorrect direct");
            int n=fetch<int>(1,B+1), low=0;
            Dist high=2*trip.direct;
            std::vector<Score> curve;
            for(int a=0;a<n;++a){
                int price=fetch<int>(low,B);
                Dist length=fetch<Dist>(trip.direct,high);
                for(int i=0;i<price;++i)mark(index);
                int size=fetch<int>(1,g.n-1);
                auto edges=read_list<int>(std::cin,size);
                auto trial=trip.evaluate(edges,twice);
                require(trial.length==length,"wrong route length");
                for(int id:trial.queries) {
                    require(fixed[id]||extra[id]==index,"uncovered segment");
                    ++hits;
                }
                uses+=price;
                curve.emplace_back(price,length);
                ++index;
                low=price+1;high=length-1;
            }
            verify.lower(int(std::distance(data.site.begin(),data.site.find(s))),trip,curve,B);
            ++curves;
        }
        if (curves%600==0) std::cerr<<curves<<' '<<index<<' '<<verify.states<<' '<<verify.decisions<<'\n';
    }
    end_of_input(std::cin);
    std::cout<<"{\"trips\":"<<curves<<",\"points\":"<<index<<",\"reports\":"<<reports
             <<",\"budget\":"<<B<<",\"additional\":"<<uses<<",\"positions\":"<<hits
             <<",\"states\":"<<verify.states<<",\"steps\":"<<verify.decisions<<"}\n";
}catch(const std::exception& e){
    std::cerr<<e.what()<<'\n';return 1;
}
