#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Triple = array<int,3>;
struct Relation{Triple coefficients; int cost_floor;};

vector<Relation> relations(int budget,int last){
 // Four homogeneous coordinates (0,p,q,r). Fix the positive sign at p.
 const int cap=budget+1;
 vector<Relation> out;
 for(int a=1;a<=cap;a+=2)for(int b=-cap;b<=cap;b++)for(int c=-cap;c<=cap;c++){
  if((abs(b)%2)!=(last==1)||(abs(c)%2)!=(last==2))continue;
  if(gcd(gcd(a,b),c)!=1)continue;
  int norm=(a+abs(b)+abs(c)+abs(a+b+c))/2;
  if(norm<=cap)out.push_back({{a,b,c},norm-1});
 }
 sort(out.begin(),out.end(),[](auto l, auto r){return l.cost_floor<r.cost_floor;});
 return out;
}
set<Triple> candidates(int budget){
 auto left=relations(budget,1),right=relations(budget,2);
 set<Triple> out;
 for(auto [u,i]:left)for(auto [v,j]:right){
  if(i+j+max(i,j)>2*budget)break;
  Triple z{u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]};
  int g=gcd(gcd(z[0],z[1]),z[2]);assert(g>0);
  for(int& x:z){x/=g;assert(abs(x)%2==1);}
  sort(z.begin(),z.end());
  if(z[1]<0)z={-z[2],-z[1],-z[0]};
  auto [p,q,r]=z;
  if(p==q||q==r||p+q==0||p+r==0||q+r==0||p+r==2*q)continue;
  out.insert(z);
 }
 return out;
}
int tree_cost(const Triple& a,int budget){
 // For three terminals, first find distances from the terminals, then minimize
 // their sum over the possible branch points in the ball around terminal 0.
 const int bound=(2*budget+1)*max(abs(a[0]),a[2]);
 array<vector<unsigned char>,3> distance;
 vector<int> anchors;
 for(int s=0;s<3;s++){
  auto& values=distance[s];
  values.resize(2*bound+1, budget+1);
  vector<int> queue{a[s]};values[bound+a[s]]=0;
  for(size_t i=0;i<queue.size();i++){
   int x=queue[i],d=values[bound+x];
   if(d==budget)break;
   for(auto t:{0,a[0],a[1],a[2]}){
    int y=2*t-x;assert(abs(y)<=bound);
    if(values[bound+y]>budget){values[bound+y]=d+1;queue.push_back(y);}
   }
  }
  for(auto t:a)if(values[bound+t]>budget)return budget+1;
  if(s==0)anchors.swap(queue);
 }
 int result=budget+1;
 for(int x:anchors)result=min(result,distance[0][x+bound]+distance[1][x+bound]+distance[2][x+bound]);
 return result;
}
int main(int argc,char**argv){
 assert(argc==2);int B=atoi(argv[1]);assert(1<=B&&B<=30);
 auto all=candidates(B);vector<int> hist(B+1);
 for(auto a:all){int n=tree_cost(a,B);if(n<=B){hist[n]++;cout<<a[0]<<','<<a[1]<<','<<a[2]<<','<<n<<'\n';}}
 cerr<<"budget "<<B<<", preliminary "<<all.size()<<", retained "<<accumulate(hist.begin(),hist.end(),0)<<"\n";
 for(int i=0;i<=B;i++)if(hist[i])cerr<<i<<" "<<hist[i]<<"\n";
}
