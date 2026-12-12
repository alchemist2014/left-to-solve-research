// Cross-check by all omitted-core mask triples and signed projection onto eight variables.
#include <array>
#include <algorithm>
#include <vector>
#include <numeric>
#include <map>
#include <iostream>
#include <cassert>
using namespace std;
using i64=long long;
using Row=array<i64,8>;
using Form=array<Row,4>;
struct Support {
    int mask,mid;
    Form form;
};
long long ranks[9]={},equality=0,zeroMate=0,disorder=0,dd=0;
map<int,int> excess;
void check(const Support &a,const Support &b,const Support &c,const int vars[13],const int sig[13]){
    Row pivot[8]={};
    int r=0;
    for(auto s:{&a,&b,&c}) for(Row v:s->form){
        for(int i=0;i<8;i++){
            if(v[i]==0)continue;
            if(!pivot[i][i]){
                pivot[i]=v;
                if(++r==8){++ranks[8];return;}
                break;
            }
            auto &p=pivot[i];
            auto x=v[i],y=p[i];
            i64 g=0;
            for(int j=i+1;j<8;j++){
                v[j]=y*v[j]-x*p[j];
                g=gcd(g,v[j]);
            }
            v[i]=0;
            if(g>1)for(int j=i+1;j<8;j++)v[j]/=g;
        }
    }
    ++ranks[r];
    // Give each free variable a scaled coordinate direction and back substitute.
    Row basis[8]={};
    for(int free=0;free<8;free++)if(!pivot[free][free]){
        basis[free][free]=1;
        for(int i=7;i>=0;i--)if(pivot[i][i]){
            auto &p=pivot[i];
            i64 x=0;
            for(int j=i+1;j<8;j++)x-=p[j]*basis[j][free];
            i64 g=gcd(x,p[i]);
            for(int j=i+1;j<8;j++)basis[j][free]*=p[i]/g;
            basis[i][free]=x/g;
        }
    }
    Row values[13]={};
    for(int i=0;i<13;i++)for(int j=0;j<8;j++)values[i][j]=sig[i]*basis[vars[i]][j];
    for(int i=0;i<13;i++)for(int j=0;j<i;j++)if(values[i]==values[j]){++equality;return;}
    for(int i=0;i<13;i++)if(vars[i]>=5){
        Row tmp=values[i];
        for(auto &x:tmp)x=-x;
        for(auto &v:values)if(v==tmp){++zeroMate;return;}
    }
    if(r!=7){
        cerr<<"unresolved nullity "<<8-r<<"\n";abort();
    }
    int h=0;
    while(pivot[h][h])++h;
    bool up=values[0][h]<values[1][h];
    for(int i=2;i<13;i++)if((values[i-1][h]<values[i][h])!=up){++disorder;return;}
    map<i64,int> diffs;
    int high=0;
    for(int i=0;i<13;i++)for(int j=0;j<i;j++)high=max(high,++diffs[values[i][h]-values[j][h]]);
    if(high<=6){cerr<<"WITNESS\n";abort();}
    ++dd;
    ++excess[high];
}
int main(){
    vector<int> masks;
    for(int m=0;m<1024;m++)if(__builtin_popcount(m)==4)masks.push_back(m);
    vector<array<int,3>> groups;
    for(int i=0;i<210;i++)for(int j=0;j<i;j++)for(int h=0;h<j;h++){
        int a=masks[i],b=masks[j],c=masks[h];
        if((a|b|c)!=1023)continue;
        if(__builtin_popcount(a&b)>1 || __builtin_popcount(b&c)>1 || __builtin_popcount(a&c)>1)continue;
        groups.push_back({i,j,h});
    }
    cout<<"cover templates "<<groups.size()<<endl;
    for(int ext=0;ext<8192;ext++)if(__builtin_popcount(ext)==3){
        int vars[13],sig[13],core[13],f=0,o=0;
        for(int i=0;i<13;i++){
            if(ext>>i&1){vars[i]=5+o++;sig[i]=1;core[i]=-1;}
            else{vars[i]=min(f,9-f);sig[i]=(f<5?1:-1);core[i]=f++;}
        }
        vector<Support> opts;
        for(int mask:masks){
            int idx[9],ix=0;
            for(int i=0;i<13;i++)if(core[i]==-1 || ((mask>>core[i])&1)==0)idx[ix++]=i;
            Support s={mask,idx[4],{}};
            for(int i=0;i<4;i++){
                for(int j:{idx[i],idx[8-i]})s.form[i][vars[j]]+=sig[j];
                s.form[i][vars[s.mid]]-=2*sig[s.mid];
            }
            opts.push_back(s);
        }
        for(auto [i,j,h]:groups){
            auto &a=opts[i],&b=opts[j],&c=opts[h];
            if(a.mid==b.mid||a.mid==c.mid||b.mid==c.mid)continue;
            check(a,b,c,vars,sig);
        }
    }
    for(int i=0;i<=8;i++)cout<<"dimension "<<8-i<<" count "<<ranks[i]<<"\n";
    cout<<"equal "<<equality<<" exterior_mate "<<zeroMate<<" disorder "<<disorder<<" difference "<<dd<<"\n";
    for(auto [m,c]:excess)cout<<"max "<<m<<" cases "<<c<<"\n";
}
