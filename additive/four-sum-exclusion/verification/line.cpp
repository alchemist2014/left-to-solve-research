#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
const int W=(1<<24)-1;
const int off[]={0,3,4,12};
int maskC(int z,int back){
 int m=0;
 for(int h=0;h<4;h++)m|=((z>>(back+12-off[h]))&1)<<h;
 return m;
}
bool allowed(int mask,bool exists,int track,unsigned& flags) {
 int d=__builtin_popcount((unsigned)mask);
 if(!exists)return d<=1;
 if(d==3)return true;
 int type=mask==3?0:mask==6?1:mask==10?2:-1;
 if(type<0)return false;
 unsigned bit=1u<<(type+3*track);
 if(bit&flags)return false;
 flags|=bit;return true;
}
struct Edge{int y;int weight;};
int main(){
 // A history has bit j for the coordinate j steps before the latest. Flags track the
 // locations whose degree is exactly two. phase is the number of bits read, capped at 25.
 unordered_map<U,int> index;vector<U> keys;vector<vector<Edge>> edges;
 auto identify=[&](U key){auto [it,ok]=index.emplace(key,(int)keys.size());if(ok){keys.push_back(key);edges.emplace_back();}return it->second;};
 identify(0);vector<int> finals;
 for(size_t x=0;x<keys.size();x++){
  U key=keys[x];int h=key&W;unsigned f=(key>>24)&63;int phase=key>>30;
  if(phase==25&&h==0){if(f==63)finals.push_back(x);continue;}
  for(int a=0;a<=1;a++){
   if(!phase&&!a)continue; // min(A)=0
   if(phase>=12&&!(h&4095)&&a)continue; // cannot bridge a gap longer than 12
   int z=h*2+a;
   unsigned flags=f;
   int m=maskC(z,0);bool c=__builtin_popcount((unsigned)m)>=2;
   if(!allowed(m,c,1,flags))continue;
   int am=0;for(int j=0;j<4;j++)
    if(__builtin_popcount((unsigned)maskC(z,off[j]))>=2)am|=1<<j;
   bool present=(z>>12)&1;
   if(phase==12&&am!=3)continue; // the minimum has exactly the two low partners
   if(!allowed(am,present,0,flags))continue;
   int cost=a&&!((z>>14)&1);
   U ykey=(z&W)+((U)flags<<24)+((U)min(25,phase+1)<<30);
   int y=identify(ykey); edges[x].push_back({y,cost});
  }
 }
 vector<vector<int>> rev(keys.size());for(int i=0;i<(int)keys.size();i++)for(auto e:edges[i])rev[e.y].push_back(i);
 vector<bool> good(keys.size());queue<int> q;for(int t:finals){good[t]=true;q.push(t);}
 while(!q.empty()){int x=q.front();q.pop();for(int u:rev[x])if(!good[u]){good[u]=true;q.push(u);}}
 assert(good[0]);
 vector<int> active;for(int i=0;i<(int)keys.size();i++)if(good[i])active.push_back(i);
 vector<int> profit(keys.size(),-9999);profit[0]=0;
 for(size_t it=0;it<=active.size();it++){
  bool changed=false;for(int x:active)if(profit[x]>=0)for(auto e:edges[x])if(good[e.y]&&profit[e.y]<profit[x]+e.weight){
   profit[e.y]=profit[x]+e.weight;changed=true;
  }
  if(!changed)break;
  assert(it<active.size());
 }
 int hi=0;for(int t:finals)hi=max(hi,profit[t]);
 cout<<"reachable "<<keys.size()<<" coaccessible "<<active.size()<<" finals "<<finals.size()<<" max_deficit "<<hi<<"\n";
 assert(hi==7);
 // Product with a deterministic language for repetitions of the observed
 // 14-bit motif, followed by zero padding. Every accepting path must match.
 const int motif=(1<<0)|(1<<1)|(1<<4)|(1<<9)|(1<<10)|(1<<12)|(1<<13);
 using Pair=pair<int,int>;
 set<Pair> pairs{{0,0}};queue<Pair> check;check.push({0,0});
 while(!check.empty()){
  auto [x,phase]=check.front();check.pop();
  if(find(finals.begin(),finals.end(),x)!=finals.end())assert(phase==14);
  for(auto e:edges[x])if(good[e.y]){
   int bit=keys[e.y]&1, next;
   if(phase==14){assert(!bit);next=14;}
   else if(!phase&&!bit){next=14;}
   else{assert(bit==((motif>>phase)&1));next=(phase+1)%14;}
   if(pairs.insert({e.y,next}).second)check.push({e.y,next});
  }
 }
 cout<<"language_check_product_states "<<pairs.size()<<" motif_offsets 0 1 4 9 10 12 13\n";

}
