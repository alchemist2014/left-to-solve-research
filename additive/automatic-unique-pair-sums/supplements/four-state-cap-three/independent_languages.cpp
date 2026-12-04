// Exhaust all labelled complete transition tables with initial state zero.
// Independent language identification by their outputs on all words of lengths 0..6.
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <iomanip>
#include <vector>
using Signature=std::array<uint64_t,2>;
int main(){
  std::map<Signature,bool> seen;
  for(int k=1;k<=4;++k){
    int tables=1; for(int i=0;i<2*k;++i)tables*=k;
    int fresh=0,quad=0;
    for(int code=0;code<tables;++code){
      int tr[4][2]{}, q=code;
      for(int i=0;i<2*k;++i){tr[i/2][i%2]=q%k;q/=k;}
      std::array<Signature,4> terms{}; std::array<int,128> end{};
      for(int j=1;j<128;++j){
        if(j>1)end[j]=tr[end[j/2]][j%2];
        terms[end[j]][(j-1)/64] |= 1ULL<<((j-1)%64);
      }
      bool full=true;
      for(int i=0;i<k;++i) full &= terms[i][0] || terms[i][1];
      if(!full)continue;
      for(int f=0;f<(1<<k);++f){
        Signature sig{};
        for(int i=0;i<k;++i)if((f>>i)&1){sig[0]|=terms[i][0];sig[1]|=terms[i][1];}
        if(seen.count(sig))continue;
        ++fresh;
        // C(n) counts accepted suffix words through length n. Its linear
        // representation on populations plus cumulative count has dimension k+1.
        std::array<int64_t,4> pop{1,0,0,0};
        std::array<int64_t,46> c{};
        for(int n=0;n<46;++n){
          c[n]=n?c[n-1]:0;
          std::array<int64_t,4> next{};
          for(int i=0;i<k;++i){
            if((f>>i)&1)c[n]+=pop[i];
            for(int d=0;d<2;++d)next[tr[i][d]]+=pop[i];
          }
          pop=next;
        }
        bool third_zero=true,second_nonzero=false;
        for(int n=5;n<=9;++n){
          third_zero &= c[n+36]-3*c[n+24]+3*c[n+12]-c[n]==0;
          second_nonzero |= c[n+24]-2*c[n+12]+c[n]!=0;
        }
        const bool h=third_zero && second_nonzero;quad+=h;seen[sig]=h;
      }
    }
    std::cout<<k<<" "<<fresh<<" "<<quad<<"\n";
  }
  for(const auto& [signature, quadratic]:seen)if(quadratic){
    std::cout<<std::hex<<signature[1]<<":"<<std::setw(16)<<std::setfill('0')<<signature[0]<<"\n";
  }
}
