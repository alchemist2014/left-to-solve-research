// Enumerate the integer box for a strongly connected four-generator component.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;

struct Results {
    long long pairs=0, candidate=0, primitive=0, failed=0, finished=0;
    int last=0;
    set<vector<int>> finite;
};
struct Search {
    int maxv, pitch;
    vector<unsigned char> grid;
    vector<int> touched;
    Results r;
    vector<int> marks, cnt, touched_counts;
    explicit Search(int limit) : maxv(limit),pitch(limit+1),grid(pitch*pitch),cnt(65536) {}

    bool from_one(int s,int t) { return t/gcd(s,t)<=10; }
    // For all b,c greater than a, impose the necessary relation n*s=i*t+j*b+k*c.
    // The optional first pass records lattice points, and the other pass intersects.
    void lines(int d,int a,int s,int t,int stage,bool first_free) {
        int floor_b=a+1;
        for(int n=1;n<=10;++n) for(int h=n*s;h>=floor_b;h-=t) {
            for(int j=0;j<=h/floor_b;++j) {
                int minn=max(0,(h-maxv*j+maxv-1)/maxv);
                int maxk=(h-j*floor_b)/(floor_b+1);
                for(int k=minn;k<=maxk;++k) {
                    if(!(j||k)) continue;
                    int lo=floor_b, hi=maxv-1, step=1;
                    if(!k) {
                        if(h%j) continue;
                        lo=hi=h/j;
                        if(lo<floor_b || lo>=maxv) continue;
                        for(int c=lo+1;c<=maxv;++c) hit(d,a,lo,c,stage,first_free);
                        continue;
                    }
                    if(!j) {
                        if(h%k) continue;
                        int c=h/k;
                        if(c>maxv) continue;
                        for(int b=lo;b<c;++b) hit(d,a,b,c,stage,first_free);
                        continue;
                    }
                    lo=max(lo,(h-k*maxv+j-1)/j);
                    hi=min(hi,(h-1)/(j+k)); // b<c
                    int common=gcd(j,k);
                    if(h%common)continue;
                    step=k/common;
                    while(lo<=hi && (h-j*lo)%k) ++lo;
                    for(int b=lo;b<=hi;b+=step) hit(d,a,b,(h-j*b)/k,stage,first_free);
                }
            }
        }
    }
    void hit(int d,int a,int b,int c,int stage,bool first_free) {
        int key=b*pitch+c;
        auto &v=grid[key];
        if(stage==1) {
            if(v==0) {v=1;touched.push_back(key);}
        } else if(v!=2 && (first_free || v==1)) {
            if(v==0) touched.push_back(key);
            v=2;
            test(d,a,b,c);
        }
    }
    // Stop as soon as the number of positive-positive pairs at a future sum
    // is >2. Later choices cannot reduce it.
    void test(int d,int a,int b,int c) {
        ++r.candidate;
        if(gcd(gcd(d,a),gcd(b,c))!=1) return;
        ++r.primitive;
        // Check membership using the heap of pending sums, skipping empty gaps.
        array<int,4> labels{d,a,b,c};int nextLabel=0;
        marks.clear();touched_counts.clear();
        vector<int> heap;
        int at=0;
        bool fail=false;
        while(nextLabel<4 || !heap.empty()) {
            int n=min(nextLabel<4?labels[nextLabel]:100000000, heap.empty()?100000000:heap.front());
            bool label=nextLabel<4 && n==labels[nextLabel];
            if(label) ++nextLabel;
            if(!heap.empty() && heap.front()==n) {
                pop_heap(heap.begin(),heap.end(),greater<int>());heap.pop_back();
            }
            int pos=cnt.at(n);
            int target=label?1:pos?2:0;
            at=n;
            if(pos>target || pos+1<target) {fail=true;break;}
            if(pos==target)continue;
            marks.push_back(n);
            for(int x:marks) {
                int y=n+x;
                if(y>=int(cnt.size())) {cerr<<"runout "<<d<<" "<<a<<" "<<b<<" "<<c<<" "<<y<<"\n";exit(4);}
                if(cnt[y]++==0) {
                    touched_counts.push_back(y);heap.push_back(y);push_heap(heap.begin(),heap.end(),greater<int>());
                }
                if(cnt[y]>2) {fail=true;at=y;break;}
            }
            if(fail) break;
        }
        for(int n:touched_counts)cnt[n]=0;
        if(fail){++r.failed;r.last=max(r.last,at);}
        else{++r.finished;r.finite.insert(marks);}
    }
    void run(int low,int high) {
        for(int d=low;d<=min(high,maxv-3);++d) for(int a=d+1;a<=min(10*d,maxv-2);++a) {
            ++r.pairs;
            bool free1=from_one(d,a), free2=from_one(a,d);
            if(!free1) lines(d,a,d,a,1,false);
            if(!free2) lines(d,a,a,d,2,free1);
            else if(!free1) for(int key:touched) test(d,a,key/pitch,key%pitch);
            else for(int b=a+1;b<maxv;++b) for(int c=b+1;c<=maxv;++c) test(d,a,b,c);
            for(int key:touched) grid[key]=0;
            touched.clear();
        }
    }
};
int main(int argc,char**args) {
    int B=argc>1?stoi(args[1]):75,lo=argc>2?stoi(args[2]):1,hi=argc>3?stoi(args[3]):B;
    if(B>1000 || B<4 || lo<1 || hi<lo)return 2;
    Search s(B);s.run(lo,hi);auto &r=s.r;
    cout<<"bound "<<B<<" range "<<lo<<" "<<hi<<" pairs "<<r.pairs<<" candidates "<<r.candidate<<" primitive "<<r.primitive<<" failed "<<r.failed<<" finite "<<r.finished<<" latest_detected_overflow "<<r.last<<"\n";
    for(auto &v:r.finite){cout<<"marks 0";for(int x:v)cout<<" "<<x;cout<<"\n";}
}
