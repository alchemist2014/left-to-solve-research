#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Int=std::uint64_t;

std::vector<bool> sieve(int n){
    std::vector<bool> pr(n+1,true);pr[0]=pr[1]=false;
    for(int i=2;i<=n/i;++i) if(pr[i])
        for(int j=i*i;j<=n;j+=i)pr[j]=false;
    return pr;
}
bool prime(Int n,const std::vector<int>& primes){
    if(n<2)return false;
    for(Int p:primes){if(p>n/p)return true;if(n%p==0)return n==p;}
    assert(static_cast<Int>(primes.back())>n/primes.back());return true;
}
Int digitdiff(Int n){
    Int result=0,power=1;
    while(n>=10){int unit=n%10;n/=10;int next=n%10;result+=power*std::abs(unit-next);power*=10;}
    return result;
}
int main(){
    const int limit=10000000;
    auto pr=sieve(limit);std::vector<int> primes;
    for(int p=2;p<=limit;++p)if(pr[p])primes.push_back(p);
    std::array<int,8> counts{};
    Int last=0;
    for(int p:primes){
        auto s=std::to_string(p);
        Int diff=0;
        for(size_t i=1;i<s.size();++i)diff=10*diff+std::abs(s[i]-s[i-1]);
        assert(diff==digitdiff(p));
        if(pr[diff]){++counts[s.size()];last=p;}
    }
    std::cout<<"A087593 counts (one through seven digits):";
    for(size_t i=1;i<counts.size();++i)std::cout<<" "<<counts[i];
    std::cout<<"; last "<<last<<"\n";

    int biggest=0,first=0,total=0;
    for(int p:primes){
        if(p==2)continue;
        if(p>2000000)break;
        Int n=Int(p)*p;
        for(int k=1;;++k){
            Int b=p+k;assert(b*b>n);
            Int r=n/b+(n%b)*b;
            if(!prime(r,primes))continue;
            // Independent least-endian digit reversal, including trailing-zero handling.
            Int copy=n,rev=0;
            while(copy){rev=rev*b+copy%b;copy/=b;}
            assert(r==rev);if(k>biggest){biggest=k;first=p;}++total;break;
        }
    }
    std::cout<<"A227864 prime roots "<<total<<"; sharp largest least offset "<<biggest<<" at first root "<<first<<"\n";

    int largest=0,hardest=0,rejected=0;
    std::vector<int> accepted{1};
    for(int k=3;k<=1000001;k+=2){
        if(k%10==5){accepted.push_back(k);continue;}
        Int ten=10;while(ten<=static_cast<Int>(k))ten*=10;
        int witness=0;
        for(int old:accepted)if(prime(old*ten+k,primes)){witness=old;break;}
        if(!witness){
            accepted.push_back(k);
            std::cout<<"A088648 nontrivial accepted: "<<k<<"\n";
        }else{
            if(witness>largest){largest=witness;hardest=k;}
            ++rejected;
        }
    }
    std::cout<<"A088648 checked all odd candidates through 1000001; rejected "<<rejected<<"; accepted "<<accepted.size()<<"; largest least blocking prefix "<<largest<<" at "<<hardest<<"\n";
}
