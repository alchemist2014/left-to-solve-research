#include <array>
#include <bit>
#include <iostream>
#include <vector>

// Each forbidden object is four vertices: two of the four complementary
// pairs of the same cube. Test vertex subsets directly, ignoring layer symmetry.
int main() {
    std::cout << "[\n";
    bool first = true;
    for (auto [m,n,expected] : std::array<std::array<int,3>,5>{
            {{2,2,32},{2,3,96},{2,4,320},{3,3,126},{3,4,312}}}) {
        auto vertex = [=](int layer,int row,int col) {
            return 1u << ((layer*m+row)*n+col);
        };
        std::vector<unsigned> forbidden;
        for(int r=0;r<m;r++) for(int s=r+1;s<m;s++)
            for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){
                unsigned pairs[4] = {
                    vertex(0,r,a)|vertex(1,s,b),vertex(0,r,b)|vertex(1,s,a),
                    vertex(0,s,a)|vertex(1,r,b),vertex(0,s,b)|vertex(1,r,a)};
                for(int i=0;i<4;i++) for(int j=0;j<i;j++)
                    forbidden.push_back(pairs[i]|pairs[j]);
            }
        int best=0, count=0;
        unsigned end=1u<<(2*m*n);
        for(unsigned mask=0;mask<end;mask++){
            int size=std::popcount(mask);
            if(size<best) continue;
            bool allowed=true;
            for(auto bad: forbidden) if((mask&bad)==bad){allowed=false;break;}
            if(!allowed) continue;
            if(size>best){best=size;count=0;}
            count++;
        }
        if(best!=m*n+1 || count!=expected) return 1;
        if(!first) std::cout << ",\n";
        first=false;
        std::cout<<"  {\"m\":"<<m<<",\"n\":"<<n<<",\"vertex_subsets\":"<<end
                 <<",\"max\":"<<best<<",\"labeled_extremizers\":"<<count<<"}";
    }
    std::cout<<"\n]\n";
}
