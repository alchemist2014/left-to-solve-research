#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using Labels=array<int,4>;
constexpr int O=15000, N=2*O+1;
struct Engine{
 int label[4]{}, state[N]{}, hits[N]{}, chosen[N]{}, pos[29]{}, quota[7]{};
 const int support[7]={14,13,11,7,3,5,9};
 int spare=0,allowed=0;
 int used=0,minimum=100000,pc=0;
 struct Change { int* cell;int value; };
 Change history[3000];int length=0;
 uint64_t nodes=0,solutions=0;
 void set(int &x,int y){assert(length<3000);history[length++]={&x,x};x=y;}
 void rollback(int k){while(length>k){auto e=history[--length];*e.cell=e.value;}}
 int neighbor(int x,int s){return 2*O+2*label[s]-x;}
 bool mark(int x,bool yes){
  assert(x>=0&&x<N);
  if(state[x])return state[x]==(yes?1:-1);
  if(!yes){
   if(__builtin_popcount((unsigned)hits[x])>=2){
    if(hits[x]!=allowed||spare)return false;
    set(spare,x);
   }
   set(state[x],-1);return true;
  }
  if(used==29||(pc&&x<pc))return false;
  set(state[x],1);

  pos[used]=x;set(used,used+1);if(x<minimum)set(minimum,x);
  for(int s=0;s<4;s++){
   int y=neighbor(x,s);assert(y>=0&&y<N);int before=hits[y];
   set(hits[y],before|(1<<s));
   if(before&&state[y]!=1){
    if(hits[y]!=allowed){if(!mark(y,true))return false;}
    else if(state[y]<0){if(spare)return false;set(spare,y);}
   }
  }
  return true;
 }
 int domain(int x){
  int yes=hits[x],no=0;
  for(int s=0;s<4;s++)if(state[neighbor(x,s)]<0)no|=1<<s;
  int z=0;
  for(int t=0;t<7;t++)
   if(quota[t]&&(support[t]&yes)==yes&&!(no&support[t])&&(t!=4||x==minimum))z|=1<<t;
  return z;
 }
 bool assign(int x,int t){
  assert(!chosen[x]);
  set(chosen[x],t+1);set(quota[t],quota[t]-1);
  if(t==4)set(pc,x);
  for(int s=0;s<4;s++)if(!mark(neighbor(x,s),support[t]&(1<<s)))return false;
  return true;
 }
 bool valid(){
  // Verify connectivity from the finished coordinate set.
  if(used!=29)return false;
  int seen[29]{};seen[0]=1;int cnt=1;
  for(int k=0;k<29;k++)for(int i=0;i<29;i++)if(seen[i])
   for(int j=0;j<29;j++)if(!seen[j])for(int s=0;s<4;s++)
    if(pos[i]+pos[j]==2*O+2*label[s]&&!seen[j]){seen[j]=1;cnt++;}
  return cnt==29;
 }
 void search(){
  ++nodes;int entry=length;
  while(true){
   int best=8,bx=0,mask=0;
   for(int j=0;j<used;j++){int x=pos[j];if(chosen[x])continue;
    int d=domain(x),c=__builtin_popcount((unsigned)d);
    if(c<=best){best=c;bx=x;mask=d;if(c==0)break;}
   }
   if(best==0)break;
   if(best==8){if(valid())solutions++;break;}
   if(best==1){if(!assign(bx,__builtin_ctz((unsigned)mask)))break;continue;}
   for(;mask;mask&=mask-1){int k=length;int t=__builtin_ctz((unsigned)mask);
    if(assign(bx,t)) search();
    rollback(k);
   }
   break;
  }
  rollback(entry);
 }
 void run(Labels a,int pair){
  for(int i=0;i<3;i++)label[i+1]=a[i];
  allowed=pair;
  assert(pair==6||pair==10);
  int qs[]={7,7,6+(pair==6),6+(pair==10),1,pair==6,pair==10};copy(qs,qs+7,quota);
  nodes=solutions=0;
  if(mark(O+a[2],true)&&mark(O+a[1],true)&&mark(O+a[0],true))search();
  rollback(0);
 }
};
int main(int argc,char**argv){
 int start=argc>1?stoi(argv[1]):0,stop=argc>2?stoi(argv[2]):1000000,jump=argc>3?stoi(argv[3]):1;
 vector<Labels> all;ifstream f("/code/list.csv");string s;
 while(getline(f,s)){replace(s.begin(),s.end(),',',' ');istringstream g(s);Labels a{};g>>a[0]>>a[1]>>a[2]>>a[3];all.push_back(a);}
 stop=min(stop,(int)all.size());
 atomic<int> next(start);
 vector<uint64_t> nodes(all.size()),solutions(all.size());
 vector<thread> workers;
 for(int j=0;j<6;j++)workers.emplace_back([&]{Engine e;
  while(true){int i=next.fetch_add(jump);if(i>=stop)break;for(int pair:{6,10}){e.run(all[i],pair);nodes[i]+=e.nodes;solutions[i]+=e.solutions;}}
 });
 for(auto& w:workers)w.join();
 for(int i=start;i<stop;i+=jump){auto a=all[i];cout<<i<<','<<a[0]<<','<<a[1]<<','<<a[2]<<','<<nodes[i]<<','<<solutions[i]<<'\n';}
}
