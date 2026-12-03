#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    bool first = true;
    std::cout << "[\n";
    for (const auto [m,n] : {std::pair{2,2},{2,3},{2,4},{3,3},{3,4}}) {
        int cells=m*n, limit=1<<cells;
        std::vector<std::array<int,4>> boxes;
        for(int a=0;a<m;++a) for(int b=a+1;b<m;++b)
            for(int i=0;i<n;++i) for(int j=i+1;j<n;++j)
                boxes.push_back({a*n+i,a*n+j,b*n+i,b*n+j});
        std::vector<std::vector<int>> values(limit,std::vector<int>(boxes.size()));
        for(int s=0;s<limit;++s) for(size_t k=0;k<boxes.size();++k)
            for(int t=0;t<4;++t) values[s][k] |= ((s>>boxes[k][t])&1)<<t;
        std::array<std::array<int,16>,16> occupancy{};
        for(int a=0;a<16;++a) for(int b=0;b<16;++b)
            for(int t=0;t<4;++t) occupancy[a][b] += ((a>>t)&1) * ((b>>(3-t))&1);
        int best[2]={0,0};
        unsigned long long extremizers[2]={0,0};
        for(int s=0;s<limit;++s) for(int t=s;t<limit;++t) {
            int size=std::popcount((unsigned)s)+std::popcount((unsigned)t);
            if(size<best[0] && size<best[1]) continue;
            bool atmost=true, even=true;
            for(size_t box=0;box<boxes.size();++box) {
                int pairs=occupancy[values[s][box]][values[t][box]];
                if(pairs>2) {atmost=false;break;}
                if(pairs==1) even=false;
            }
            if(!atmost) continue;
            for(int rule=0;rule<2;++rule) if(rule==0 || even) {
                if(size>best[rule]) {best[rule]=size;extremizers[rule]=0;}
                if(size==best[rule]) extremizers[rule]+=1+(t!=s);
            }
        }
        if(best[0]!=m*n+m+n-2 || best[1]!=best[0]) return 1;
        if(m>=3 && n>=3 && (extremizers[0]!=2u*m*n || extremizers[1]!=2u*m*n)) return 2;
        if(!first) std::cout << ",\n"; first=false;
        std::cout << "  {\"rows\":" << m << ",\"columns\":" << n
                  << ",\"layer_pairs\":" << 1ULL*limit*limit << ",\"maximum\":" << best[0]
                  << ",\"extremal_under_cap\":" << extremizers[0]
                  << ",\"extremal_under_zero_or_two\":" << extremizers[1] << "}";
    }
    std::cout << "\n]\n";
}
