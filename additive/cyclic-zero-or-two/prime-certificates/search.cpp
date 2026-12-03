#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <cstdio>
using Bits = unsigned __int128;
using U64 = uint64_t;
using namespace std;

int p, maxmarks;
bool certificate;
void tag(int n) { if(certificate) putchar(n); }
Bits mask, diagonals[128];
U64 nodes, solutions;
array<U64, 30> histogram{};
Bits bit(int i) {return Bits(1)<<i;}
int first(Bits x) {auto lo=U64(x);return lo?__builtin_ctzll(lo):64+__builtin_ctzll(U64(x>>64));}
int count(Bits x) {return __builtin_popcountll(U64(x))+__builtin_popcountll(U64(x>>64));}
Bits rot(Bits x,int a) {return ((x<<a)&mask)|(x>>(p-a));}
U64 reverse64(U64 x) {
    x=((x>>1)&0x5555555555555555ull)|((x&0x5555555555555555ull)<<1);
    x=((x>>2)&0x3333333333333333ull)|((x&0x3333333333333333ull)<<2);
    x=((x>>4)&0x0f0f0f0f0f0f0f0full)|((x&0x0f0f0f0f0f0f0f0full)<<4);
    return __builtin_bswap64(x);
}
Bits reflect_bits(Bits x) {
    Bits rev=(Bits(reverse64(U64(x)))<<64)|reverse64(U64(x>>64));
    return rot(rev>>(128-p),1);
}
struct State {
    Bits marks=0, single=0, full=0;
    bool add(int x) {
        if(marks&bit(x))return true;
        Bits new_sums=rot(marks|bit(x),x);
        if(full&new_sums)return false;
        full|=single&new_sums;
        single^=new_sums;
        marks|=bit(x);
        return true;
    }
};
void dfs(State state,Bits allowed,int k) {
    ++nodes;++histogram[k];
    if(!state.single){
        tag(252); ++solutions;
        cerr<<"solution "<<k<<" "<<U64(state.marks>>64)<<" "<<U64(state.marks)<<"\n";
        if(k>=maxmarks)return;
        while(allowed){int x=first(allowed);allowed^=bit(x);State next=state;
            if(next.add(x))dfs(next,allowed,k+1);}
        return;
    }
    if(k>=maxmarks || count(state.single)>maxmarks*(maxmarks+1)/2-k*(k+1)/2){tag(253);return;}
    Bits bad=0;
    for(Bits f=state.marks;f;f&=f-1) bad|=rot(state.full,p-first(f));
    allowed&=~bad;
    for(Bits f=allowed;f;f&=f-1){int x=first(f);if(state.full&diagonals[x])allowed^=bit(x);}
    if(!allowed){tag(254);return;}
    Bits available=allowed|state.marks, minus=reflect_bits(available);
    int least=999,s0=-1;
    Bits best=0;
    for(Bits f=state.single;f;f&=f-1){
        int s=first(f);
        Bits ends=available&rot(minus,s);
        // Exclude both endpoints of the one complete old pair.
        ends &= ~(state.marks&rot(reflect_bits(state.marks),s));
        if(k+1==maxmarks)
            ends &= state.marks|rot(reflect_bits(state.marks),s)|bit((s+(s%2)*p)/2);
        if(!ends){tag(s);return;}
        int num=(count(ends)+1)/2;
        if(num<least){least=num;s0=s;best=ends;if(num==1)break;}
    }
    tag(s0);
    while(best) {
        int x=first(best),y=(s0+p-x)%p;
        best&=~(bit(x)|bit(y));State next=state;
        if(next.add(x)&&next.add(y)){
            int n=count(next.marks);
            if(n<=maxmarks)dfs(next,allowed&~next.marks,n);
        }
    }
}
int main(int argc,char**argv){
    if(argc!=3 && argc!=4)return 1;certificate=argc==4;p=atoi(argv[1]);maxmarks=atoi(argv[2]);
    if(p<3||p>127||maxmarks<3||maxmarks>=30)return 2;
    mask=bit(p)-1; for(int x=0;x<p;++x)diagonals[x]=bit(2*x%p);
    for(int x=0;x<p;++x)assert(reflect_bits(bit(x))==bit((p-x)%p));
    State seed;seed.add(0);seed.add(1);seed.add(p-1);
    dfs(seed,mask&~seed.marks,3);
    cerr<<"p "<<p<<" cap "<<maxmarks<<" nodes "<<nodes<<" normalized_solutions "<<solutions<<"\n";
    cerr<<"by_size";for(int k=3;k<=maxmarks;++k)cerr<<" "<<histogram[k];cerr<<"\n";
}
