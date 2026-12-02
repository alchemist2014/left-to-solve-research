#include <array>
#include <algorithm>
#include <iostream>
#include <numeric>
int main(int argc,char** argv) {
  const int maxn=argc>1 ? std::stoi(argv[1]) : 22;
  const int heads[][3]={{1,2,4},{1,2,12},{1,6,4},{1,10,4},{1,10,12},{1,10,20},{3,2,4},{3,6,4},{3,6,12},{5,2,4},{5,6,4},{5,10,4},{5,14,4},{7,2,4}};
  for(int n=6;n<=maxn;n++) {
    const long long m=(1LL<<n)+9;
    long long best=m,unit=0; int winning=-1;
    for(long long u=1;u<=m/2;u++){
      if(std::gcd(u,m)!=1) continue;
      long long x=8*u%m,tail=0;
      for(int j=3;j<n&&tail<best;j++){tail=std::max(tail,std::min(x,m-x));x=2*x%m;}
      if(tail>=best) continue;
      for(int j=0;j<14;j++){
        long long temp=tail;
        for(auto h:heads[j]){x=h*u%m; temp=std::max(temp,std::min(x,m-x));}
        if(temp<best){best=temp;unit=u;winning=j;}
      }
    }
    std::cout<<n<<" "<<winning<<" "<<unit<<" "<<best<<" "<<3*best-m<<std::endl;
  }
}
