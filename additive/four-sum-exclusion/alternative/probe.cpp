// Local extension checker, radius 9. Values are evaluations at the rays
// of the weight cone. Stars use increasing label order a,b,c,d.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using namespace std;
using Vec=array<int,3>;
using Occupancy=vector<unsigned char>; // unknown, in, out

Vec sum(Vec x, const Vec& y) {
    for (int i=0;i<3;++i) x[i]+=y[i];
    return x;
}
Vec opposite(Vec x) {
    for (auto& t:x) t=-t;
    return x;
}
// True if an inequality holds strictly throughout the cone interior.
bool smaller(const Vec& a,const Vec& b) {
    return a!=b && a[0]<=b[0] && a[1]<=b[1] && a[2]<=b[2];
}

struct Decision {
    array<unsigned char,5> known{};
    int ways=0, event=-1;
};
// The input tuple uses base three, with the center in the least significant
// position. Enumerate each subset of the four neighboring positions directly.
Decision tables[2][3][2][16][243];

void prepare() {
    for(int low=0;low<2;++low) for(int mode=-1;mode<=1;++mode)
    for(int side=0;side<2;++side) for(int banned=0;banned<16;++banned)
    for(int key=0;key<243;++key) {
        Decision& answer=tables[low][mode+1][side][banned][key];
        for(int center=1;center<=2;++center) for(int bits=0;bits<16;++bits) {
            int neighbors=__builtin_popcount(static_cast<unsigned>(bits));
            int event=-1;
            if(center==1 && neighbors!=3) {
                if(neighbors!=2) continue;
                if(bits==3 && side==1) event=3; // sink
                else {
                    if(!(bits & (1<<low))) continue;
                    if((bits&12)==0) continue;
                    event=(bits&8)?1:0;
                    if(mode>=0 && mode!=event) continue;
                }
            }
            if(center==2 && neighbors>1) {
                if(mode<0 || neighbors!=2 || !(bits & (1<<(1-low))) ||
                   !(bits & (1<<(2+mode)))) continue;
                event=2;
            }
            if(event>=0 && (banned & (1<<event))) continue;
            array<unsigned char,5> values{};
            values[0]=static_cast<unsigned char>(center);
            for(int i=0;i<4;++i) values[i+1]=(bits&(1<<i))?1:2;
            int code=key;
            bool agree=true;
            for(auto t:values) {
                if(code%3!=0 && code%3!=t) agree=false;
                code/=3;
            }
            if(!agree) continue;
            if(answer.ways==0) {
                answer.known=values;
                answer.event=event;
            } else {
                for(int j=0;j<5;++j)
                    if(answer.known[j]!=values[j]) answer.known[j]=0;
                answer.event=-1;
            }
            ++answer.ways;
        }
    }
}

struct Site {
    Vec at;
    int parity, side;
};

struct Patch {
    int low; // index of zero among a,b
    Vec v,u,vw;
    vector<Site> point;
    vector<array<int,5>> star;
    Occupancy initial;
    uint64_t visits=0;
    int pattern=-2;
    Patch(int e, const array<Vec,3>& rays):low(1-e) {
        for(int k=0;k<3;++k) {
            v[k]=rays[k][0];
            u[k]=rays[k][1];
            vw[k]=v[k]+rays[k][2];
        }
        // Directed displacements from A to B along a,b,c,d.
        array<Vec,4> jump{u,Vec{},opposite(v),opposite(vw)};
        array<int,4> flip{1,0,1-e,1-e};
        map<Vec,int> index[2];
        auto add_site=[&](const Vec& x,int parity,int side) {
            int id=static_cast<int>(point.size());
            auto it=index[side].emplace(x,id);
            if(it.second) point.push_back({x,parity,side});
            int found=it.first->second;
            assert(parity==point[found].parity);
            return found;
        };
        add_site(Vec{},0,0);
        for(int depth=0;depth<9;++depth) {
            int end=static_cast<int>(point.size());
            for(int pos=static_cast<int>(star.size());pos<end;++pos) {
                auto src=point[pos];
                array<int,5> a{};
                a[0]=pos;
                for(int j=0;j<4;++j) {
                    Vec step=src.side?opposite(jump[j]):jump[j];
                    a[j+1]=add_site(sum(src.at,step),src.parity^flip[j],1-src.side);
                }
                star.push_back(a);
            }
        }
        initial.assign(point.size(),0);
        const Vec zero{};
        for(size_t z=0;z<point.size();++z) {
            auto x=point[z];
            if(x.at==zero || (x.side && x.at==u)) continue;
            if(smaller(x.at,v)) initial[z]=2;
        }
        for(int i=0;i<=4;++i) {
            int k=star[0][i];
            unsigned char want=(i<3)?1:2;
            assert(initial[k]==0 || initial[k]==want);
            initial[k]=want;
        }
    }
    bool propagate(Occupancy& status) const {
        int first[2][4];
        for(auto& row:first) fill(row,row+4,-1);
        int used[2]={0,0};
        bool again=true;
        while(again) {
            again=false;
            for(int j=static_cast<int>(star.size())-1;j>=1;--j) {
                const auto& a=star[j];
                int code=0;
                for(int k=4;k>=0;--k) code=3*code+status[a[k]];
                int s=point[j].side;
                int blocked=used[s];
                for(int f=0;f<4;++f) if(first[s][f]==j) blocked^=1<<f;
                const Decision& d=tables[low][pattern+1][s][blocked][code];
                if(!d.ways) return false;
                for(int k=0;k<5;++k) if(!status[a[k]] && d.known[k]) {
                    status[a[k]]=d.known[k];
                    again=true;
                }
                if(d.event<0 || first[s][d.event]==j) continue;
                int ev=d.event;
                assert(first[s][ev]<0);
                first[s][ev]=j;
                used[s]|=1<<ev;
                again=true;
                int other=first[1-s][ev];
                if(ev!=3 && other<0) continue;
                Vec end=point[j].at;
                int parity=point[j].parity;
                if(ev!=3) {
                    end=sum(end,point[other].at);
                    parity^=point[other].parity;
                }
                if(parity!=low || smaller(end,vw) || smaller(end,u)) return false;
                for(size_t k=0;k<point.size();++k) if(smaller(end,point[k].at)) {
                    if(status[k]==1) return false;
                    status[k]=2;
                }
            }
        }
        return true;
    }
    bool test(Occupancy status) {
        ++visits;
        if(!propagate(status)) return false;
        // Branch on one unassigned occupancy visible from the root component.
        vector<int> component{0};
        vector<bool> seen(point.size());
        seen[0]=true;
        int unknown=-1;
        bool edge=false;
        for(size_t i=0;i<component.size();++i) {
            size_t j=static_cast<size_t>(component[i]);
            if(j>=star.size()) {edge=true;continue;}
            for(int k:star[j]) {
                if(status[k]==0 && unknown==-1) unknown=k;
                if(status[k]==1 && !seen[k]) {
                    component.push_back(k);
                    seen[k]=true;
                }
            }
        }
        if(unknown<0) return edge || component.size()%8==(pattern<0?0u:2u);
        status[unknown]=2;
        if(test(status)) return true;
        status[unknown]=1;
        return test(std::move(status));
    }
};

int main() {
    prepare();
    int kind,e;
    int rows[3]={},unresolved[3]={};
    uint64_t totals[3]={};
    while(cin>>kind>>e) {
        assert(0<=kind && kind<=2 && (e==0 || e==1));
        array<Vec,3> rays{};
        for(auto& v:rays) for(int& x:v) {
            if(!(cin>>x)) return 2;
            assert(0<=x && x<500);
        }
        Patch graph(e,rays);
        cout<<kind<<" "<<rows[kind]++<<" "<<e;
        for(auto& v:rays) for(int x:v) cout<<" "<<x;
        for(int mode=-1;mode<=1;++mode) {
            graph.pattern=mode;
            graph.visits=0;
            bool hit=graph.test(graph.initial);
            unresolved[kind]+=hit;
            totals[kind]+=graph.visits;
            cout<<" "<<(hit?"+":"-")<<graph.visits;
        }
        cout<<"\n";
    }
    for(int i=0;i<3;++i) {
        cerr<<"family "<<i<<", cases "<<3*rows[i]<<", calls "<<totals[i]
            <<", unresolved "<<unresolved[i]<<"\n";
    }
    assert(rows[0]==12 && rows[1]==1200 && rows[2]==4946);
}
