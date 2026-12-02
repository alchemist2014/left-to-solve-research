#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;

bool prime(I n) {
    if(n<2) return false;
    for(I j=2;j*j<=n;++j) if(n%j==0) return false;
    return true;
}
I modpow(I x,I e,I p) {
    I w=1;
    while(e) {
        if(e%2) w=w*x%p;
        x=x*x%p;
        e/=2;
    }
    return w;
}
int fold(I x,int N) {
    int y=x%N;
    return min(y,N-y);
}
struct Field {
    int N;
    I p, root;
    vector<I> cosines;
    Field(int m,I start) : N(m), p(start) {
        while(!prime(p) || (p-1)%N!=0) p+=N;
        vector<int> divisors;
        for(int q=2;q<=N;++q) if(N%q==0 && prime(q)) divisors.push_back(q);
        for(I g=2;;++g) {
            root=modpow(g,(p-1)/N,p);
            bool full=true;
            for(int q:divisors) if(modpow(root,N/q,p)==1) full=false;
            if(full) break;
        }
        assert(modpow(root,N,p)==1);
        vector<I> powers(N+1,1);
        for(int j=1;j<=N;++j) powers[j]=powers[j-1]*root%p;
        cosines.resize(N);
        for(int j=0;j<N;++j) cosines[j]=(powers[j]+powers[N-j])%p;
    }
    bool permits(int a,int b) const {
        I value=1;
        int x=0,y=0;
        for(int k=1;k<=N/2;++k) {
            x+=a;if(x>=N) x-=N;
            y+=b;if(y>=N) y-=N;
            value=value*(1+cosines[x]+cosines[y])%p;
            if(!value) return false;
        }
        for(I u : {1,2}) {
            if(u>1 && N%3) continue;
            if(value==u || value==p-u) return true;
        }
        return false;
    }
};
int main(int argc,char**argv) {
    int maxn=argc>1?stoi(argv[1]):13;
    cout<<"{\n  \"rows\": [\n";
    for(int n=3;n<=maxn;++n) {
        int N=(1<<n)+5;
        Field first(N,2LL*N+1),second(N,first.p+N);
        int candidates=0,survive=0;
        vector<array<int,2>> others;
        for(int a=1;a<=N/2;++a) {
            if(N%a) continue;  // normalize first displacement to gcd with N
            vector<bool> known(N/2+1);
            for(auto [r,s]:vector<array<int,2>>{{1,2},{1,3},{3,4}}) {
                for(int m=1;m<=N/2;++m) if(gcd(m,N)==1) {
                    int x=fold((I)m*r,N),y=fold((I)m*s,N);
                    if(x==a) known[y]=true;
                    if(y==a) known[x]=true;
                }
            }
            for(int b=1;b<=N/2;++b) {
                if(b==a || gcd(gcd(a,b),N)>1) continue;
                ++candidates;
                bool passes=first.permits(a,b) && second.permits(a,b);
                assert(!known[b] || passes);
                if(passes) {
                    ++survive;
                    if(!known[b]) others.push_back({a,b});
                }
            }
        }
        cout<<"    {\"n\":"<<n<<",\"N\":"<<N<<",\"candidates\":"<<candidates<<",\"p1\":"<<first.p<<",\"root1\":"<<first.root<<",\"p2\":"<<second.p<<",\"root2\":"<<second.root<<",\"survivors\":"<<survive<<",\"extra\":[";
        for(size_t i=0;i<others.size();++i)
            cout<<(i?",":"")<<"["<<others[i][0]<<","<<others[i][1]<<"]";
        cout<<"]}"<<(n==maxn?"":",")<<"\n";
    }
    cout<<"  ]\n}\n";
}
