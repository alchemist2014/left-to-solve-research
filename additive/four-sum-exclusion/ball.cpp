// Exhaustive local branching in the four-label reflection graph. Coordinates
// are the coefficients of (v,u,w). Sides A and B have numbers 0 and 1.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <set>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using V=array<int,3>;
struct Point { int side; V x; int dist; };
using Bits=uint32_t;
Bits bit(int m){return Bits(1)<<m;}
int single(Bits v){return __builtin_popcount(v)==1?__builtin_ctz(v):-1;}
V H{},F{},G{};
// The first case uses formal coordinates, the second reduces modulo H.
// The final case uses actual integers in the first component.
int mode = 0;
int piv=-1;
V norm(V x){
    if(mode!=1)return x;
    int a=x[piv],b=H[piv];
    int m=a/b-(a%b<0);
    for(int i=0;i<3;i++)x[i]-=m*H[i];
    return x;
}
V add(V x,V y,int sign=1){for(int k=0;k<3;k++) x[k]+=sign*y[k]; return norm(x);}
V origin{0,0,0}, U{0,1,0}, V0{1,0,0}, VW{1,0,1};
V moveA[4]={origin,U,{-1,0,0},{-1,0,-1}};
vector<Point> ball;
map<pair<int,V>,int> ids;
vector<array<int,5>> cells;
int get(int side,V x,int d){
    auto [it,newpt]=ids.emplace(make_pair(side,x),(int)ball.size());
    if(newpt) ball.push_back({side,x,d});
    return it->second;
}
void init(int R){
    ball.clear(); ids.clear(); cells.clear(); get(0,origin,0);
    for(int k=0;k<(int)ball.size();k++){
        auto [s,x,d]=ball[k];
        if(d==R) break;
        array<int,5> row{k};
        for(int h=0;h<4;h++)row[h+1]=get(s^1,add(x,moveA[h],s?-1:1),d+1);
        cells.push_back(row);
    }
}
int E,rare; // E is the bit of the central low edge. rare=-1 for even k.
array<int,3> order{0,1,2};
bool positive(V x){
    if(mode==1) {
        int f=0,g=0;
        for(int y=0;y<3;y++){f+=F[y]*x[y];g+=G[y]*x[y];}
        return (f>=0&&g>=0&&(f||g));
    }
    if(mode==2)return x[0]>0;
    int y=0;
    for(int k:order){y+=x[k];if(y<0)return false;}
    return x!=origin;
}
int special[32];
Bits initdom[2],pos[5],neg[5];
void masks(){
    // Bit 0 of each pattern describes the center, bits 1,...,4 its neighbors.
    fill(special,special+32,-1);
    for(int j=0;j<5;j++)for(int m=0;m<32;m++)
        ((m>>j)&1?pos:neg)[j]|=bit(m);
    Bits d=bit(0)|bit(2)|bit(4)|bit(8)|bit(16);
    for(int i=1;i<=4;i++)d|=bit(31-(1<<i));
    for(int h=0;h<2;h++)if(rare<0||rare==h){
        int m=1+(2<<E)+(8<<h);
        d|=bit(m);
        special[m]=h;
    }
    if(rare>=0){
        int m=(2<<(1-E))+(8<<rare);
        d|=bit(m);
        special[m]=2;
    }
    initdom[0]=d;
    initdom[1]=d|bit(7);
    special[7]=3;
}
using Sites=vector<signed char>; // -1 unknown, 0 absent, 1 present
struct State {
    Sites occ;
    vector<Bits> dom;
    int owner[2][4]={{-1,-1,-1,-1},{-1,-1,-1,-1}};
};
long long nodes,closed;
bool update(State& a){
    bool changed;
    do{
        changed=false;
        for(int c=0;c<(int)cells.size();c++){
            Bits d=a.dom[c];
            if(single(d)>=0){
                for(int j=0;j<5;j++)assert(a.occ[cells[c][j]]==((single(d)>>j)&1));
                continue;
            }
            int s=ball[c].side;
            auto z=cells[c];
            for(int j=0;j<5;j++){
                int value=a.occ[z[j]];
                if(value>=0)d&=value?pos[j]:neg[j];
            }
            for(int h=0;h<4;h++){
                int t=a.owner[s][h];
                if(t>=0)d&=~a.dom[t];
            }
            if(!d)return false;
            for(int j=0;j<5;j++)if(a.occ[z[j]]<0){
                if(!(d&pos[j])){a.occ[z[j]]=0;changed=true;}
                if(!(d&neg[j])){a.occ[z[j]]=1;changed=true;}
            }
            a.dom[c]=d;
            int m=single(d);
            if(m<0||special[m]<0)continue;
            changed=true;
            int h=special[m];
            a.owner[s][h]=c;
            int opp=a.owner[1-s][h];
            if(h!=3&&opp<0)continue;
            V T=ball[c].x;
            if(h!=3)T=add(T,ball[opp].x);
            // A unique mask at both copies (or the sink by itself) fixes T.
            int parity = mode==2 ? T[0] : (1-E)*T[0]+T[1];
            if((parity-(1-E))%2)return false;
            if(positive(add(VW,T,-1))||positive(add(U,T,-1)))return false;
            for(int y=0;y<(int)ball.size();y++)if(positive(add(ball[y].x,T,-1))){
                if(a.occ[y]==1)return false;
                a.occ[y]=0;
            }
        }
    }while(changed);
    return true;
}
// Branch only on the occupied connected component of the origin.
// If a branch touches the boundary without contradictions, return unresolved.
bool possible(State a){
    nodes++;
    assert(nodes<1000000);
    if(!update(a))return false;
    vector<int> q{0};
    Sites seen(ball.size());
    seen[0]=1;
    int best=33,pick=-1;
    bool reaches=false;
    for(int k=0;k<(int)q.size();k++){
        int y=q[k];
        if(y>=(int)cells.size()){reaches=true;continue;}
        int n=__builtin_popcount(a.dom[y]);
        if(n>1&&n<best){best=n;pick=y;}
        for(int z:cells[y])if(!seen[z]&&a.occ[z]==1){q.push_back(z);seen[z]=1;}
    }
    if(pick<0){
        if(!reaches && q.size()%8!=(rare<0 ? 0u : 2u)){closed++;return false;}
        return true;
    }
    for(Bits m=a.dom[pick];m;m&=m-1){
        int b=__builtin_ctz(m);
        State child=a;
        for(int j=0;j<5;j++)child.occ[cells[pick][j]]=(b>>j)&1;
        if(possible(move(child)))return true;
    }
    return false;
}
int main(){
    // Each input row gives id, mode, E and three vectors.
    // Mode 0 uses the descending permutation in H.
    // Mode 1 uses H for the primitive relation, F,G for cone generators.
    // Mode 2 uses H=(v,u,w) for the actual gaps.
    int id,serial=0;
    while(cin>>id){
        assert(id==serial++);
        cin>>mode>>E;
        for(auto v:{&H,&F,&G})for(int& x:*v)cin>>x;
        assert(cin&&0<=mode&&mode<=2&&(E==0||E==1));
        if(mode==0){
            order=H;
            V sorted=order;sort(sorted.begin(),sorted.end());
            assert((sorted==V{0,1,2}));
        }else if(mode==1){
            piv=(H[0]?0:H[1]?1:2);
            assert(H[piv]>0&&gcd(H[0],gcd(H[1],H[2]))==1);
            assert((H[0]*(1-E)+H[1])%2==0);
            for(V ray:{F,G})assert(inner_product(H.begin(),H.end(),ray.begin(),0)==0);
        }else{
            auto [v,u,w]=H;
            assert(v>0&&u>0&&w>0&&u%2&&w%2==0&&v%2==1-E);
            V0={v,0,0};U={u,0,0};VW={v+w,0,0};
            moveA[1]=U;moveA[2]={-v,0,0};moveA[3]={-v-w,0,0};
        }
        if(mode!=2){
            V0={1,0,0};U={0,1,0};VW={1,0,1};
            moveA[1]=U;moveA[2]={-1,0,0};moveA[3]={-1,0,-1};
        }
        init(9);
        assert(ball.size()<=729);
        for(auto row:cells)assert((set<int>(row.begin(),row.end()).size()==5));
        cout<<id<<" "<<mode<<" "<<ball.size()<<" "<<cells.size();
        for(rare=-1;rare<=1;rare++){
            masks();
            State a;
            a.occ.assign(ball.size(),-1);
            for(int y=1;y<(int)ball.size();y++){
                auto [s,x,t]=ball[y];
                if(s&&(x==origin||x==norm(U)))continue;
                if(positive(add(V0,x,-1)))a.occ[y]=0;
            }
            a.occ[0]=1;
            for(int j=1;j<=4;j++){
                int c=cells[0][j];
                assert(a.occ[c]!=int(j>2));
                a.occ[c]=(j<=2);
            }
            for(auto row:cells)a.dom.push_back(initdom[ball[row[0]].side]);
            a.dom[0]=bit(7);
            nodes=closed=0;
            bool ok=possible(move(a));
            cout<<" "<<nodes<<" "<<closed<<" "<<ok;
        }
        cout<<"\n";
    }
    assert(cin.eof()&&serial==6158);
}
