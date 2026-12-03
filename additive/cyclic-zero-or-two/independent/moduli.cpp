// Independently exhaust the balanced-size problem. Recompute each cyclic
// multiset and prioritize a missing midpoint partner of a marked vertex.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
struct Census{
    int p,cap;
    set<vector<int>> seen;
    vector<vector<int>> solutions;
    Census(int prime,int max_size):p(prime),cap(max_size){}
    void search(vector<int> a){
        sort(a.begin(),a.end());
        if(!seen.insert(a).second)return;
        array<bool,128> marked{};
        array<int,128> r{};
        for(size_t i=0;i<a.size();++i){
            marked[a[i]]=true;
            for(size_t j=i;j<a.size();++j)if(++r[(a[i]+a[j])%p]>2)return;
        }
        int target=-1;
        for(int x:a)if(r[2*x%p]==1)target=2*x%p;
        if(target==-1)for(int s=0;s<p;++s)if(r[s]==1)target=s;
        if(target==-1){
            solutions.push_back(a);
            if(int(a.size())<cap)for(int x=0;x<p;++x)if(!marked[x]){
                auto next=a;
                next.push_back(x);
                search(next);
            }
            return;
        }
        if(int(a.size())==cap)return;
        for(int x=0;x<p;++x){
            int y=(p+target-x)%p;
            if(x>y || (marked[x] && marked[y]))continue;
            if(int(a.size())+!marked[x]+(!marked[y] && x!=y)>cap)continue;
            auto next=a;
            if(!marked[x])next.push_back(x);
            if(x!=y && !marked[y])next.push_back(y);
            search(next);
        }
    }
};
int main(int argc, char** argv){
    bool only47=argc==2 && std::string(argv[1])=="--all-sizes-47";
    if(argc!=1 && !only47) return 2;
    for(int p=3;p<=127;p+=2){
        if(only47 && p!=47) continue;
        bool prime=true;
        for(int j=2;j*j<=p;++j)if(p%j==0)prime=false;
        if(!prime)continue;
        int cap=0;
        for(int k=3;k<=p;++k){
            if(k*(k+1)%4==0 && k*(k-1)<=3*(p-1) && k*(k+1)<=4*p && (p<=43 || only47 || k<=8))cap=k;
        }
        Census c(p,cap);
        if(cap>=3)c.search({0,1,p-1});
        cout<<p<<" "<<cap<<" "<<c.seen.size()<<" "<<c.solutions.size()<<"\n";
        for(auto a:c.solutions){
            assert((p==3 && a.size()==3) || (p==5 && a.size()==4));
            cout<<"marks"; for(int x:a)cout<<" "<<x;
            cout<<"\n";
        }
    }
}
