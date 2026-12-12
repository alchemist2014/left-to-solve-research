#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=array<int,3>;
struct Relation{V v; int dist;};
vector<Relation> symbolic(int start,int target){
 V initial{}; initial[start]=1;
 vector<V> layer{initial}; set<V> visited{initial};
 vector<Relation> answer;
 for(int d=0;d<=20;d++){
  vector<V> next;
  for(V x:layer){
   V rel=x; rel[target]--; answer.push_back({rel,d});
   if(d==20) continue;
   for(int label=-1;label<3;label++){
    V y={-x[0],-x[1],-x[2]}; if(label!=-1)y[label]+=2;
    if(visited.insert(y).second) next.push_back(y);
   }
  }
  layer.swap(next);
 }
 return answer;
}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
int steiner(V a){
 int bound=41*max(abs(a[0]),a[2]);
 array<vector<unsigned char>,3> ball;
 for(int i=0;i<3;i++){
  auto& dist=ball[i];dist.resize(2*bound+1,21);
  vector<int> layer{a[i]}; dist[a[i]+bound]=0;
  for(int d=0;d<20;d++){
   vector<int> next;
   for(int x:layer) for(int t:{0,a[0],a[1],a[2]}){
    int y=2*t-x; assert(abs(y)<=bound);
    if(dist[y+bound]==21) {dist[y+bound]=d+1;next.push_back(y);}
   }
   layer.swap(next);
  }
 }
 int best=21;
 for(int x=-bound;x<=bound;x++) best=min(best,ball[0][x+bound]+ball[1][x+bound]+ball[2][x+bound]);
 return best;
}
int main(){
 array<vector<Relation>,3> equations{symbolic(0,1),symbolic(0,2),symbolic(1,2)};
 set<V> candidates;
 for(int i=0;i<3;i++)for(int j=0;j<i;j++)for(auto s:equations[i]){
  for(auto t:equations[j]){
   if(s.dist+t.dist+max(s.dist,t.dist)>40)break;
   V a=cross(s.v,t.v); int g=gcd(gcd(a[0],a[1]),a[2]);assert(g>0);
   if(a[1]==0)continue;
   int den=a[1]<0?-g:g; for(int& x:a)x/=den;
   if(!(a[0]<a[1]&&a[1]<a[2]))continue;
   if((a[0]%2)==0||(a[1]%2)==0||(a[2]%2)==0)continue;
   if(a[0]+a[1]==0||a[0]+a[2]==0||a[1]+a[2]==0||a[0]+a[2]==2*a[1]) continue;
   candidates.insert(a);
  }
 }
 map<int,int> hist; cerr<<"candidates "<<candidates.size()<<'\n';
 for(V a:candidates){int n=steiner(a);if(n<=20){hist[n]++;cout<<a[0]<<','<<a[1]<<','<<a[2]<<','<<n<<'\n';}}
 for(auto [s,f]:hist) cerr<<s<<" "<<f<<'\n';
}
