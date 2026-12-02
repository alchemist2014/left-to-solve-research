#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>

using Int = std::int64_t;

Int magnitude(Int x, Int modulus) {
    const Int residue = x % modulus;
    return std::min(residue, modulus-residue);
}

int main() {
    for (int n=4; n<=22; ++n) {
        const Int p = Int{1} << n;
        const Int order = p+4;
        const Int q = order/4;
        std::array<Int, 4> minimum{order/2, order/2, order/2, order/2};
        std::array<Int, 4> witness{1, 1, 1, 1};
        Int trials = 0;
        for (Int u=1; u<order/2; u+=2) {
            if (std::gcd(u,order) != 1) continue;
            ++trials;
            std::array<Int, 4> row{order/2,2,0,0};
            for (int i=0; i<n; ++i) {
                const Int coin = Int{1} << i;
                if (i<n-2) row[1]=std::max(row[1],magnitude((4*coin)*u,order));
                row[2]=std::max(row[2],magnitude((coin+(i==n-1))*u,order));
                row[3]=std::max(row[3],magnitude((coin+(i>=n-2))*u,order));
            }
            for (int f=1; f<4; ++f) {
                if (row[f]<minimum[f]) {
                    minimum[f]=row[f];
                    witness[f]=u;
                }
            }
        }
        const Int best=*std::min_element(minimum.begin(),minimum.end());
        if (n>=6 && (n%2==0 ? 48*best!=17*p+64 :
                      n%3!=0 ? 48*best!=19*p+64 : 192*best!=77*p+512)) return 1;
        if (n>=6 && (5*minimum[1]<2*order || 5*minimum[0]<2*order)) return 2;
        if (n>=6) {
            const Int u=n%2==0 ? (p+2)/6 : n%3!=0 ? order/3-1 : order/6+17;
            Int radius=0;
            for (int i=0;i<n;++i) {
                const Int coin=(Int{1}<<i)+(i>=n-2);
                radius=std::max(radius,magnitude(coin*u,order));
            }
            if (std::gcd(u,order)!=1 || radius!=best || magnitude(q*u,order)!=q) return 3;
        }
        std::cout<<n<<' '<<order<<' '<<trials;
        for (Int x : minimum) std::cout<<' '<<x;
        for (Int x : witness) std::cout<<' '<<x;
        std::cout<<'\n';
    }
}
