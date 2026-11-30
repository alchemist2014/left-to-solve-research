// Enumerate reduced set partitions by canonical first-appearance block labels.
// Reduced means that no block is a singleton or contains two cyclic neighbors.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

struct Counter {
    int n;
    std::array<int, 24> labels{}, first{}, last{}, prev{}, sizes{};
    uint64_t reduced = 0, genus3 = 0;
    explicit Counter(int order) : n(order) {}

    void visit(int i, int blocks, int singles) {
        if (singles > n-i) return;
        if (i == n) {
            ++reduced;
            // f(i) is the previous element in the block containing i+1 mod n.
            int f[24];
            for (int j=0; j<n; ++j) {
                int s=(j+1==n)?0:j+1;
                f[j]=(s==first[labels[s]])?last[labels[s]]:prev[s];
            }
            unsigned unseen=(1u<<n)-1;
            int faces=0;
            while (unseen) {
                int j=std::countr_zero(unseen);
                do {
                    unseen^=1u<<j;
                    j=f[j];
                } while (unseen & (1u<<j));
                ++faces;
            }
            if (blocks+faces+6==n+1) ++genus3;
            return;
        }
        for (int b=0;b<blocks;++b) {
            if ((i && labels[i-1]==b) || (i==n-1 && b==0)) continue;
            if (singles==n-i && sizes[b]!=1) continue;
            labels[i]=b;
            prev[i]=last[b];
            last[b]=i;
            ++sizes[b];
            visit(i+1,blocks,singles-(sizes[b]==2));
            --sizes[b];
            last[b]=prev[i];
        }
        if (singles+1<=n-i-1) {
            labels[i]=blocks;
            first[blocks]=last[blocks]=i;
            sizes[blocks]=1;
            visit(i+1,blocks+1,singles+1);
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    int limit=std::atoi(argv[1]);
    if (limit<2 || limit>23) return 2;
    for (int n=2;n<=limit;++n) {
        Counter c(n);
        c.visit(0,0,0);
        std::cout<<n<<" "<<c.reduced<<" "<<c.genus3<<std::endl;
    }
}
