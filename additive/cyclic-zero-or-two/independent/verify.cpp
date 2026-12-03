// Private crosscheck. Cap-compatible prefixes are stored by their parity mask.
// Intersect the list with its reversal before reconstructing either tail.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;
using U = uint64_t;
struct Prefix { unsigned signature, marks; };
constexpr int limit = 300;

static void collect(int d, int x, U marks, U occupied, U twice, vector<Prefix>& pool){
    if(x>d){
        U singleton=(occupied ^ twice) & ((U{2}<<d)-1);
        if((singleton>>d)&1) pool.push_back({unsigned(singleton),unsigned(marks)});
        return;
    }
    collect(d,x+1,marks,occupied,twice,pool);
    U added=(marks<<x)|(U{1}<<(2*x));
    if(!(added&twice))
        collect(d,x+1,marks|(U{1}<<x),occupied|added,twice|(occupied&added),pool);
}
static unsigned flipped(unsigned v,int d){
    unsigned out=0;
    for(int j=0;j<=d;++j) out|=((v>>j)&1u)<<(d-j);
    return out;
}
bool prime(int p){
    if(p<2) return false;
    for(int j=2;j*j<=p;++j) if(p%j==0) return false;
    return true;
}
struct Tail { vector<int> marks; int stop; };
static Tail tail(unsigned marks,int d){
    Tail out{{},limit+1};
    array<int,2*limit+1> sums{};
    for(int j=0;j<=d;++j) if((marks>>j)&1u){
        for(int earlier:out.marks) ++sums[earlier+j];
        ++sums[2*j]; out.marks.push_back(j);
    }
    // Beyond d a mark is forced precisely by odd positive-pair parity.
    // An excess is detected only upon reaching its coordinate.
    for(int j=d+1;j<=limit;++j){
        if(j>2*out.marks.back() || sums[j]>2){out.stop=j; break;}
        if(sums[j]==1){
            for(int earlier:out.marks) ++sums[earlier+j];
            ++sums[2*j]; out.marks.push_back(j);
        }
    }
    return out;
}
int main(){
    for(int d=1;d<=31;d+=2){
        vector<Prefix> pool;
        collect(d,1,1,1,0,pool);
        sort(pool.begin(),pool.end(),[](auto a,auto b){return a.signature<b.signature;});
        long compatible=0,beyond=0,tests=0;
        for(size_t i=0;i<pool.size();++i){
            auto x=pool[i];
            assert(!i || pool[i-1].signature!=x.signature);
            int g=0; for(int j=1;j<=d;++j) if((x.signature>>j)&1u) g=gcd(g,j);
            if(g!=1) continue;
            auto rev=flipped(x.signature,d);
            auto found=lower_bound(pool.begin(),pool.end(),rev,[](auto p,unsigned key){return p.signature<key;});
            if(found==pool.end() || found->signature!=rev) continue;
            ++compatible;
            auto a=tail(x.marks,d), b=tail(found->marks,d);
            int stop=min(a.stop,b.stop);
            beyond+=stop>limit;
            for(int m:a.marks){
                if(m<=d || m>=stop || !prime(2*m-d))continue;
                vector<int> A,B;
                for(int j:a.marks)if(j<=m)A.push_back(j);
                for(int j:b.marks)if(j<=m)B.push_back(m-j);
                reverse(B.begin(),B.end());
                if(A!=B)continue;
                int p=2*m-d; vector<int> counts(p);
                ++tests;
                for(size_t j=0;j<A.size();++j)for(size_t k=j;k<A.size();++k)++counts[(A[j]+A[k])%p];
                if(all_of(counts.begin(),counts.end(),[](int n){return n==0 || n==2;})){
                    cout<<"solution "<<d<<" "<<p;
                    for(int a:A)cout<<" "<<a;
                    cout<<"\n";
                }
            }
        }
        cout<<"width "<<d<<" "<<pool.size()<<" "<<compatible<<" "<<beyond<<" "<<tests<<"\n";
        assert(!beyond);
    }
}
