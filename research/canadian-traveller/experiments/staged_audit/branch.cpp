// Independent reverse checker for conditional integer price lower bounds.
// A branch may require or forbid crossing a chain's jth report threshold.
// The required case allows an early crossing of the chain at the full price
// of its mandatory levels. The forbidden case clips the departure deadline.
#include "experiments/shared_audit/index.hpp"
#include <array>
#include <iostream>
#include <queue>
#include <tuple>
namespace audit {
using namespace replay;
using Label=std::tuple<Cm,Cm,int,int,int>;
constexpr int MAX_FREE=4;
constexpr Cm MAX_PRICE=1000000000000000LL;

struct ConditionalPrices {
    const Index &map;
    // Each entry stores the backtrack distance for the next increase of
    // the directional interval-cover optimum, in order from the exit.
    std::vector<std::vector<Cm>> tier,charge;
    std::vector<Cm> maximum,change;
    std::vector<int> mandatory,upper,bit,locked,charged,touched,limited;
    int mask=0;
    Cm labels=0,trials=0,prices=0,leaves=0;
    explicit ConditionalPrices(const Index &net): map(net),tier(net.arcs.size()),
       charge(net.m),change(net.m),mandatory(net.m),upper(net.m,net.physical),
       bit(net.m),locked(net.m) {
        for(int a=0;a<int(net.arcs.size());++a){
            const auto &arc=net.arcs[a];
            const auto &chain=net.chains[arc.road];
            int n=int(chain.positions.size());
            auto length=[&](int i){return chain.positions[arc.tail==chain.u?n-1-i:i].length;};
            std::vector<int> opt(1,0);
            for(int j=0;j<n;++j){
                int value=1+opt.back();
                Cm total=length(j);
                for(int k=j-1;k>=0;--k){
                    total+=length(k);
                    if(total>25000)break;
                    value=std::min(value,1+opt[k]);
                }
                if(value>opt.back())tier[a].push_back(arc.backtrack[n-1-j]);
                opt.push_back(value);
            }
        }
    }

    void configure(std::istream &in){
        for(int e:limited){
            mandatory[e]=0;
            upper[e]=map.physical;
            bit[e]=0;
        }
        for(int e:charged)charge[e].clear();
        limited.clear();charged.clear();mask=0;
        int count=integer(in,0,200,"too many branches");
        for(int x=0;x<count;++x){
            int e=integer(in,0,map.m-1,"invalid restricted chain");
            check(mandatory[e]==0 && upper[e]==map.physical,"duplicate restriction");
            int lo=integer(in,0,map.physical,"invalid lower depth");
            int hi=integer(in,lo,map.physical,"invalid upper depth");
            if(lo>0){
                check(mask<127,"too many compulsory chain crossings");
                bit[e]=mask+1;
                mask=2*mask+1;
            }
            mandatory[e]=lo;upper[e]=hi;
            limited.push_back(e);
        }
        int entries=integer(in,0,map.physical,"excess prices");
        for(int x=0;x<entries;++x){
            int e=integer(in,0,map.m-1,"bad toll chain");
            int j=integer(in,0,int(map.chains[e].positions.size())-1,"invalid priced level");
            check(locked[e]!=0,"unreserved positive toll");
            if(charge[e].empty())charged.push_back(e);
            if(int(charge[e].size())<=j)charge[e].resize(j+1);
            check(charge[e][j]==0,"duplicate toll");
            charge[e][j]=number(in,1,1000000000,"bad toll");
            ++prices;
        }
    }

    Cm deadline(int a,int k,Cm direct,const Target &goal)const{
        auto &arc=map.arcs[a];
        int e=arc.road;
        if(change[e]==-1 || k==int(tier[a].size()))return 2*direct;
        Cm z=tier[a][k],local=goal.clear[arc.tail];
        if(z<0 || local<0)return -1;
        if(goal.first[arc.tail]==e){
            if(goal.extra[arc.tail]<0)return -1;
            local+=goal.extra[arc.tail];
        }
        return 2*(direct+change[e]-z)-local;
    }

    void verify(std::istream &in){
        int i=map.site(in),j=map.site(in);
        check(i!=j,"empty demand");
        Cm quote=number(in,1,MAX_PRICE,"bad lower claim");
        Cm unit=number(in,0,1000000000,"invalid default");
        int free=integer(in,0,MAX_FREE,"unsupported number of free levels");
        configure(in);
        for(int p:touched)maximum[p]=-1;
        touched.clear();
        const int states=(mask+1)*map.n*(free+1);
        if(int(maximum.size())<states)maximum.resize(states,-1);
        auto idx=[&](int v,int seen,int spare) {
            return (seen*(free+1)+spare)*map.n+v;
        };
        auto &goal=map.target[j];
        int s=map.vertex[i],t=map.vertex[j];
        const auto &prefix=map.source[i];
        Cm direct=prefix[t];
        for(auto [e,d]:goal.changes[i])change[e]=d;
        std::priority_queue<Label> pending;
        pending.emplace(quote-1,direct,t,0,free);
        while(!pending.empty()){
            auto [budget,slack,v,seen,left]=pending.top();
            pending.pop();
            int state=idx(v,seen,left);
            if(slack<=maximum[state])continue;
            if(maximum[state]==-1)touched.push_back(state);
            maximum[state]=slack;
            ++labels;
            if(v==s){
                check(seen!=mask,"conditional lower claim fails");
                continue;
            }
            for(int a:map.incoming[v]){
                const Arc &arc=map.arcs[a];
                int u=arc.tail,e=arc.road;
                if(prefix[u]<0 || u==t || (bit[e]&seen))continue;
                int next=seen|bit[e];
                Cm last=slack+prefix[v]-map.chains[e].length;
                if(last-prefix[u]<=maximum[idx(u,next,left)])continue;
                const int cap=std::min(upper[e],int(tier[a].size()));
                Cm total=0;
                std::array<Cm,MAX_FREE> top{};
                std::array<Cm,MAX_FREE+1> saved{};
                for(int r=0;r<=left;++r)saved[r]=maximum[idx(u,next,left-r)];

                // k is a permitted paid depth, even when an earlier crossing
                // would trigger fewer tolls. To waive r of these k tolls,
                // always waive the r largest. All prices are nonnegative.
                for(int k=0;k<=cap;++k) {
                    if(k>=mandatory[e]) {
                        Cm delay=std::min(last,deadline(a,k,direct,goal))-prefix[u];
                        Cm waiver=0;
                        for(int r=0;r<=std::min(k,left);++r) {
                            if(r)waiver+=top[r-1];
                            Cm cash=budget-(total-waiver);
                            if(cash>=0 && delay>saved[r]){
                                pending.emplace(cash,delay,u,next,left-r);
                                saved[r]=delay;
                            }
                        }
                        // Later levels cannot improve the time bound. Their
                        // extra tolls can be ignored by considering this prefix.
                        if(delay==last-prefix[u])break;
                    }
                    Cm price=k<int(charge[e].size())?charge[e][k]:(locked[e]?0:unit);
                    total+=price;
                    for(int r=0;r<left;++r)if(price>top[r])std::swap(price,top[r]);
                }
            }
        }
        for(auto [e,d]:goal.changes[i])change[e]=0;
        ++trials;
    }

    void run(std::istream &in){
        std::string cmd;
        while(in>>cmd){
            if(cmd=="L"){
                ++leaves;
                int n=integer(in,0,map.m,"wrong reservation count");
                std::fill(locked.begin(),locked.end(),0);
                for(int k=0;k<n;++k){
                    int e=integer(in,0,map.m-1,"bad reservation");
                    check(!locked[e],"duplicate reservation");
                    locked[e]=1;
                }
            } else if(cmd=="C" && leaves>0)verify(in);
            else throw std::runtime_error("unexpected command");
        }
        check(in.eof(),"truncated proof");
        std::cout<<"{\"leaves\":"<<leaves<<",\"claims\":"<<trials<<",\"entries\":"<<prices<<",\"labels\":"<<labels<<"}\n";
    }
};
}
int main(int argc,char **argv)try{
    replay::check(argc==2,"expected index");
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    std::ifstream data(argv[1]);
    replay::Index map(data);
    audit::ConditionalPrices(map).run(std::cin);
    return 0;
}catch(const std::exception &err){
    std::cerr<<err.what()<<'\n';return 2;
}
