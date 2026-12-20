#include "price.hpp"
#include <iostream>
#include <random>

using namespace panel;
using namespace audit;

int main() {
    std::mt19937 rng(2007);
    int runs=0,unequal=0;
    for(int i=0;i<300;++i) {
        Graph g(5);
        for(int e=0;e<10;++e) {
            int x=e<4?e:int(rng()%5), y=e<4?e+1:int(rng()%4);
            if (e>=4 && y>=x) ++y;
            std::vector<Dist> back;
            Dist w=4+rng()%20;
            if(rng()%2) back={0,w-3,w-2};
            g.add(x,y,w,{3*e,3*e+1,3*e+2},
                  {0,2,3},back);
        }
        Target idx(g,4,{0});
        Trip p(idx,0);
        std::vector<std::vector<int>> paths;
        std::vector<int> current;
        std::function<void(int,int,Dist)> visit=[&](int u,int seen,Dist d) {
            if(d>2*p.direct || (seen>>u & 1)) return;
            if(u==4) {paths.push_back(current); return;}
            for(int a:g.out[u]) {
                auto& e=g.arcs[a];
                current.push_back(e.edge);
                visit(e.to,seen | 1<<u,d+e.w);
                current.pop_back();
            }
        };
        visit(0,0,0);
        for(int trial=0;trial<12;++trial) {
            std::vector<Toll> tolls;
            Dist extra=trial%3;
            for(int a=0;a<int(g.arcs.size());++a)
                for(int q=1;q<=3;++q)
                    if(rng()%3) tolls.push_back({a,q,1+Dist(rng()%901)});
            auto got=quote(p,tolls,extra);
            auto best=std::make_pair(INF,INF);
            Cut wanted;
            for(auto& path:paths) {
                auto audit=p.evaluate(path,RATIOS[5]);
                Dist cost=extra*audit.queries.size();
                int x=0;
                Cut marks;
                for(int e:path) {
                    int a=g.departure(x,e);
                    x=g.arcs[a].to;
                    int q=0;
                    for(int id:audit.queries) q+=int(id/3==e);
                    if(q) marks.push_back({a,q});
                    for(auto f:tolls) if(f.arc==a && f.need<=q) cost+=f.price;
                }
                if(path==got.path) {
                    wanted=marks;
                    require(cost==got.cost && audit.length==got.length,"walk cost differs");
                }
                best=std::min(best,std::make_pair(cost,audit.length));
            }
            require(std::find(paths.begin(),paths.end(),got.path)!=paths.end(),"invalid witness");
            require(wanted==got.events && best==std::make_pair(got.cost,got.length),
                    "wrong assignment, cost or length");
            // Charge every previously unused chain its physical report
            // cost. Derive sparse cumulative tolls with the same minimum.
            Dist span=trial%4==0?INF:(trial%4==1?0:(trial%4==2?4:7));
            std::vector<Dist> cm;
            for(const auto& e:g.edges) {
                Dist w=g.arcs[g.departure(e.u,int(cm.size()/3))].w;
                cm.insert(cm.end(),{2,1,w-3});
            }
            Spare spare(g,cm,span);
            for(int e=0;e<int(g.edges.size());++e)
                if(rng()%2) spare.locked[e]=1;
            std::vector<Toll> dense=tolls;
            for(int a=0;a<int(g.arcs.size());++a) {
                auto& arc=g.arcs[a];
                auto ids=g.edges[arc.edge].ids;
                if(arc.from==g.edges[arc.edge].u) std::reverse(ids.begin(),ids.end());
                Dist used=0;
                int reports=0;
                for(int j=0;j<3;++j) {
                    bool more=!j || used+cm[ids[j]]>span;
                    if(more) ++reports, used=0;
                    used+=cm[ids[j]];
                    require(spare.count(a,j+1)==(spare.locked[arc.edge]?0:reports),
                            "wrong default price");
                    if(!more || spare.locked[arc.edge]) continue;
                    auto it=std::find_if(dense.begin(),dense.end(),[&](auto x){
                        return x.arc==a && x.need==j+1;
                    });
                    if(it==dense.end()) dense.push_back({a,j+1,700});
                    else it->price+=700;
                }
            }
            std::vector<Toll> thin;
            auto lifted=quote(p,tolls,700,&spare,&thin);
            auto full=quote(p,dense);
            auto small=quote(p,thin);
            require(lifted.cost==full.cost && full.cost==small.cost,
                    "change in minimum after sparsification");
            for(auto x:thin) {
                Dist deficit=0;
                for(auto y:thin) if(y.arc==x.arc && y.need<=x.need) deficit+=y.price;
                for(auto y:dense) if(y.arc==x.arc && y.need<=x.need) deficit-=y.price;
                require(deficit<=0,"sparsified price is larger");
            }
            ++runs;
            unequal+=int(got.length>p.direct);
        }
    }
    require(unequal>100,"test did not exercise the two objectives");
    std::cout<<"PASS "<<runs<<" prices, "<<unequal<<" detours\n";
}
