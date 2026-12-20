// Fixed-list decisions and clause necessity, including arbitrary departures.
#include "oracle.hpp"
#include <iostream>
#include <random>
#include <set>

using namespace panel;
using namespace audit;

Dist direct(const Trip &trip, const std::vector<char>& known) {
    std::vector<int> path;
    std::set<int> seen;
    Dist best=INF;
    std::function<void(int,Dist)> visit = [&](int u,Dist elapsed) {
        if (elapsed>2*trip.direct || elapsed>=best || seen.count(u)) return;
        if (u==trip.target.t) {
            auto row=trip.evaluate(path,RATIOS[5]);
            for (int id:row.queries) if (!known.at(id)) return;
            best=elapsed;
            return;
        }
        seen.insert(u);
        for (int a:trip.graph.out[u]) {
            auto &arc=trip.graph.arcs[a];
            path.push_back(arc.edge);
            visit(arc.to,elapsed+arc.w);
            path.pop_back();
        }
        seen.erase(u);
    };
    visit(trip.s,0);
    return best;
}

int main() {
    Graph g(2);
    g.add(0,1,10,{0,1,2},{0,8,9},{0,1,2});
    g.add(0,1,15,{3,4,5},{0,6,9},{0,6,9});
    Target index(g,1,{0});
    Trip p(index,0);
    Oracle o(p);
    std::vector<char> known(6);
    auto bounds=covered(g,known);
    Cut cut=o.separate(bounds);
    require(cut==Cut{{0,2},{2,2}}, "need both alternative suffixes");
    require(o.proves(cut) && !o.proves({{2,2}}) && !o.proves({{0,3},{2,2}}),
            "unsafe cut strengthening");
    for (int mask=0; mask<64; ++mask) {
        for (int i=0;i<6;++i) known[i]=(mask>>i)&1;
        auto cap=covered(g,known);
        auto got=o.route(cap);
        require(o.possible(cap)==(got!=INF),"early complement split");
        require(o.reverse_check(cap)==(got!=INF),"reverse search mismatch");
        require(got==((mask&6)==6?10:(mask&48)==48?15:INF),"partial suffix");
    }
    Target back(g,0,{1});
    Trip rev(back,1);
    Oracle rev_oracle(rev);
    require(rev_oracle.route(bounds)==10,"reverse prefix");
    for (int price:{10,15,16}) {
        Graph m(6);
        auto add=[&](int x,int y,Dist d){m.add(x,y,d,{int(m.edges.size())},{0},{});};
        for (int s=0;s<=1;++s) {
            add(s,s+2,5); add(s+2,5,5); add(s,4,5); add(5,s,100); add(s,1-s,100);
        }
        add(4,5,price);
        for (int t:{0,1,5}) {
            Target idx(m,t,{0,1,5});
            for (int s:{0,1,5}) if (s!=t) {
                Trip trip(idx,s);
                Oracle solver(trip);
                std::vector<char> reports(11);
                require((solver.route(covered(m,reports))==INF)==(t==5),"zero-report trips");
                reports[10]=1;
                require(solver.route(covered(m,reports))==
                         (t==5?(price==16?INF:price+5):100),"single shared report");
            }
        }
    }
    int checks=0, rejected=0;
    std::mt19937 rng(711);
    for (int j=0;j<120;++j) {
        Graph m(5);
        for (int e=0;e<9;++e) {
            int from=e<4?e:int(rng()%5), to=e<4?e+1:int(rng()%4);
            if (e>=4 && to>=from) ++to;
            if(j%3==0) {
                static constexpr int tail[]={0,1,0,2,0,3,0,0,0};
                static constexpr int head[]={1,4,2,4,3,4,1,2,3};
                from=tail[e]; to=head[e];
            }
            std::vector<Dist> reverse;
            if (rng()%2 && j%3!=0) reverse={0};
            m.add(from,to,1+rng()%20,{e},{0},reverse);
        }
        Target idx(m,4,{0});
        Trip trip(idx,0);
        Oracle solver(trip);
        std::vector<Cut> all;
        for (int mask=0;mask<512;++mask) {
            std::vector<char> reports(9);
            for(int e=0;e<9;++e) reports[e]=(mask>>e)&1;
            auto cap=covered(m,reports);
            auto expected=direct(trip,reports);
            std::vector<int> path;
            require(solver.route(cap,&path)==expected,"different earliest distance");
            require(solver.possible(cap)==(expected!=INF),"two fronts disagree");
            require(solver.reverse_check(cap)==(expected!=INF),"latest source time");
            ++checks;
            if(expected==INF) {
                auto c=solver.separate(cap,mask%2);
                require(!c.empty() && solver.proves(c),"invalid conflict");
                for (auto [a,q]:c) require(q>cap[a],"conflict already hit");
                ++rejected;
                if (std::find(all.begin(),all.end(),c)==all.end()) all.push_back(c);
            } else {
                auto proof=trip.evaluate(path,RATIOS[5]);
                require(expected==proof.length,"incorrect route");
                for(int e:proof.queries) require(reports[e],"unbought report");
                for(auto &c:all) {
                    bool ok=false;
                    for(auto [a,q]:c) ok|=(cap[a]>=q);
                    require(ok,"valid plan rejected by earlier cut");
                }
            }
        }
    }
    require(rejected>=2048,"small suite has too few conflicts");
    std::cout<<"PASS "<<checks<<" fixed lists, "<<rejected<<" rejected\n";
}
