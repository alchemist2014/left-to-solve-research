// A400041. Verify the obstruction for nine independent rows on eight columns.
// Requires the previously verified rows.cpp lemma for at most seven columns.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>

namespace {
using Rows = std::array<int,9>;
using Perm = std::array<int,256>;
std::vector<Perm> actions;
std::vector<int> masks, subsets[10];
Rows rows{};
long long visited[10], passed[10];
int pop(int x) { return __builtin_popcount(x); }
int bit(int i) { return 1<<i; }

// In a lexicographically minimal sorted list, each prefix must also be minimal.
bool canonical(int h) {
    for (const auto& perm : actions) {
        std::array<int,4> t{};
        int least = 256;
        for (int i=0; i<h; ++i) {
            t[i] = perm[rows[i]];
            least = std::min(least, t[i]);
        }
        if (least>15) continue;
        for (int i=1; i<h; ++i)
            for (int j=i; j>0 && t[j]<t[j-1]; --j) std::swap(t[j],t[j-1]);
        for (int i=0; i<h; ++i) {
            if (t[i]<rows[i]) return false;
            if (t[i]>rows[i]) break;
        }
    }
    return true;
}

// Use each selected row and each of its union columns exactly once.
bool cycle(int start, int i, int rest, int pool) {
    if (!rest) return (rows[start] & rows[i] & pool)!=0;
    for (int x=rest; x; x&=x-1) {
        int j = __builtin_ctz(x);
        for (int y=rows[i]&rows[j]&pool; y; y&=y-1)
            if (cycle(start,j,rest^bit(j),pool^(y&-y))) return true;
    }
    return false;
}

bool exclude(int s) {
    int cols = 0, twice = 0;
    for (int x=s; x; x&=x-1) {
        int row = rows[__builtin_ctz(x)];
        twice |= cols & row;
        cols |= row;
    }
    int b = pop(s);
    if (pop(cols)>b) return false;
    if (b<=6 || pop(cols)<b) return true; // previous obstruction, including 8 on 7
    if (twice!=cols) {
        // The unique row hitting a singleton column can be removed.
        if (b==7) return true; // six rows remain on at most six columns
        for (int y=cols^twice; y; y&=y-1) {
            int m = y & -y;
            for (int x=s; x; x&=x-1) if (rows[__builtin_ctz(x)]&m) {
                if (exclude(s^(x&-x))) return true;
                break;
            }
        }
        return false;
    }
    int i = __builtin_ctz(s);
    return cycle(i,i,s^bit(i),cols);
}

void generate(int n, int pos) {
    ++visited[n];
    if (n>=2 && n<=4 && !canonical(n)) return;
    for (int s : subsets[n]) if (exclude(s)) return;
    ++passed[n];
    if (n==9) return;
    for (int i=pos; i<int(masks.size()); ++i) {
        rows[n] = masks[i];
        bool ok = true;
        // A larger intersection would give a lexicographically smaller pair.
        if (n>=2) for (int j=0; j<n; ++j)
            if (pop(rows[n]&rows[j])>pop(rows[0]&rows[1])) { ok=false; break; }
        if (ok) generate(n+1,i);
    }
}
} // namespace

int main() {
    // Test a subset as soon as its last row is added, largest subsets first.
    for (int n=4; n<=9; ++n)
        for (int k=std::min(n,8); k>=4; --k)
            for (int s=bit(n-1); s<bit(n); ++s)
                if (pop(s)==k) subsets[n].push_back(s);
    for (int m=0; m<256; ++m) if (pop(m)==4) masks.push_back(m);
    std::array<int,8> p = {0,1,2,3,4,5,6,7};
    do {
        Perm a{};
        for (int m : masks)
            for (int i=0; i<8; ++i) if (m&bit(i)) a[m] |= bit(p[i]);
        actions.push_back(a);
    } while (std::next_permutation(p.begin(),p.end()));
    rows[0] = 15;
    generate(1,0);
    std::cout << "rows visited passed\n";
    for (int i=1; i<=9; ++i)
        std::cout << i << ' ' << visited[i] << ' ' << passed[i] << '\n';
    return passed[9]!=0;
}
