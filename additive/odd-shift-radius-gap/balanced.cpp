#include <algorithm>
#include <iostream>
#include <numeric>
#include <vector>
int main(int argc,char** argv) {
  const int maxn=argc>1 ? std::stoi(argv[1]) : 22;
  for(int n=6;n<=maxn;n++) {
    const long long m=(1LL<<n)+9;
    std::vector<long long> best(n+1,m),unit(n+1);
    std::vector<long long> prefix(n+1),suffix(n+1);
    for(long long u=1;u<=m/2;u++) {
      if(std::gcd(u,m)!=1) continue;
      long long x=u;
      for(int i=0;i<n;i++) {
        long long y=3*x%m;
        prefix[i+1]=std::max(prefix[i],std::min(y,m-y));
        suffix[i]=std::min(x,m-x);
        x=(2*x)%m;
      }
      for(int i=n-1;i>=0;i--) suffix[i]=std::max(suffix[i+1],suffix[i]);
      for(int b=0;b<=n;b++) {
        const auto rad=std::max(prefix[b],suffix[b]);
        if(rad<best[b]) {best[b]=rad;unit[b]=u;}
      }
    }
    const int b=std::min_element(best.begin(),best.end())-best.begin();
    std::cout<<n<<" "<<b<<" "<<unit[b]<<" "<<best[b]<<" "<<3*best[b]-m<<" "<<best[n/2]<<" "<<unit[n/2]<<std::endl;
  }
}
