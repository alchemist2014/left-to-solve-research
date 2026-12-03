// Direct search over increasing integer sets. No slope or chamber argument.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Census {
    int width;
    std::vector<int> marks{0};
    std::vector<int> reps;
    std::array<std::array<std::uint64_t, 32>, 8> totals{};
    std::uint64_t visited = 0;

    explicit Census(int n) : width(n), reps(2*n+1) { reps[0] = 1; }

    void visit() {
        ++visited;
        int largest = marks.back();
        int singleton = std::count(reps.begin(), reps.end(), 1);
        if (singleton <= 7) ++totals[singleton].at(marks.size());
        int frozen = std::count(reps.begin(), reps.begin()+largest+1, 1);
        for (int next = largest + 1; next <= width; ++next) {
            if (next > largest+1 && reps[next-1] == 1) ++frozen;
            if (frozen > 7) break;
            // next+a for different a are distinct and all less than 2*next.
            if (std::any_of(marks.begin(),marks.end(),[&](int a){ return reps[a+next]>=2; })) continue;
            for (int a:marks) ++reps[a+next];
            ++reps[next+next];
            marks.push_back(next);
            visit();
            marks.pop_back();
            --reps[next+next];
            for (int a:marks) --reps[a+next];
        }
    }
};

int main(int argc,char** argv) {
    int width = argc==2 ? std::atoi(argv[1]) : 32;
    if (width<1 || width>128) return 2;
    Census census(width);
    census.visit();
    std::cout << "width,visited,singletons,marks,normalized_sets\n";
    for(int u=0;u<=7;++u) for (int m=1;m<32;++m)
        if(auto n=census.totals[u][m]) std::cout<<width<<','<<census.visited<<','<<u<<','<<m<<','<<n<<'\n';
}
