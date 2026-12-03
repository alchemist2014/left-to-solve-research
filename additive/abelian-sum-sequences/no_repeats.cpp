// Exhaust all abelian group types through order 27, including diagonal-free pair counts.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask = uint32_t;

vector<vector<int>> cyclic_factors(int n, int previous = 2) {
    if (n == 1) return {{}};
    vector<vector<int>> out;
    for (int d=previous; d<=n; ++d) {
        int q=2;
        while (q*q<=d && d%q) ++q;
        if (q*q>d) q=d;
        int r=d;
        while (r%q==0) r/=q;
        if (r!=1 || n%d) continue;
        for (auto v:cyclic_factors(n/d,d)) {
            v.insert(v.begin(),d);
            out.push_back(v);
        }
    }
    return out;
}

struct Check {
    int n;
    vector<int> factors;
    vector<vector<int>> add;
    vector<int> counts, members;
    set<Mask> seen;
    long long states=0;
    Check(int n,vector<int> fac):n(n),factors(fac),add(n,vector<int>(n)),counts(n) {
        for (int i=0;i<n;++i) for (int j=0;j<n;++j) {
            int a=i,b=j,mult=1;
            for (int d:factors) {
                add[i][j]+=((a%d+b%d)%d)*mult;
                a/=d;b/=d;mult*=d;
            }
        }
    }
    void visit(int lo,int k,int cap,Mask mask) {
        ++states;
        if (static_cast<int>(members.size())==k) {
            for (int v:counts) if (v!=cap) throw runtime_error("incomplete count");
            seen.insert(mask);
            return;
        }
        for (int x=lo; x<=n-(k-static_cast<int>(members.size()));++x) {
            bool ok=true;
            for (int y:members) if (counts[add[x][y]]>=cap) ok=false;
            if (!ok) continue;
            for (int y:members) ++counts[add[x][y]];
            members.push_back(x);
            visit(x+1,k,cap,mask|(Mask(1)<<x));
            members.pop_back();
            for (int y:members) --counts[add[x][y]];
        }
    }
    void run() {
        for (int k=2;k<=n;++k) if ((k*(k-1))%(2*n)==0) visit(0,k,k*(k-1)/(2*n),0);
        int t=1,h=n;
        while (h%2==0) {h/=2;t*=2;}
        bool elementary=true;
        for (int d:factors) if(d%2==0 && d>2) elementary=false;
        Mask full=(Mask(1)<<n)-1;
        set<Mask> expected;
        if(n>1 && n%2==1) expected.insert(full);
        if(elementary && h>1 && t>1 && (h==t-1 || h==t+1)) {
            // The odd Hall subgroup consists of points whose dyadic coordinates vanish.
            vector<int> id(n);
            for (int x=0;x<n;++x) {
                int a=x,y=0,mult=1;
                for (int d:factors) {
                    if(d%2==0){y+=mult*(a%d);mult*=d;}
                    a/=d;
                }
                id[x]=y;
            }
            for(int b=0;b<t;++b) {
                Mask base=full;
                for(int x=0;x<n;++x) if(id[x]==b) base^=Mask(1)<<x;
                if (h==t-1) expected.insert(base);
                else for(int x=0;x<n;++x) if(id[x]==b) expected.insert(base|(Mask(1)<<x));
            }
        }
        if(expected!=seen) throw runtime_error("classification mismatch");
        cout <<n<<" ";
        for(int d:factors) cout<<d<<".";
        cout<<" "<<states<<" "<<seen.size()<<"\n";
    }
};
int main(){
    for(int n=1;n<=27;++n) for (auto f:cyclic_factors(n)) Check(n,f).run();
}
