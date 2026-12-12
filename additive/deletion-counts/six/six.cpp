#include <bits/stdc++.h>
using namespace std;
using T = array<int,3>;
// Half the l1 norm after restoring the coefficient of the central label.
int norm(T a){return (abs(a[0])+abs(a[1])+abs(a[2])+abs(a[0]+a[1]+a[2]))/2;}
int gd(T a){return gcd(gcd(a[0],a[1]),a[2]);}
vector<T> generate(int m){
 vector<T> v;
 for(int i=1;i<=m+1;i+=2)for(int j=-m-1;j<=m+1;j++)if(j%2)for(int k=-m-1;k<=m+1;k++)if(k%2==0){
 T a{i,j,k};if(norm(a)<=m+1&&gd(a)==1)v.push_back(a);}
 sort(v.begin(),v.end(),[](T a,T b){return norm(a)<norm(b);});
 return v;
}
// n is one more than the allowed Steiner tree length.
set<T> triples(int n) {
 auto U=generate(n-1);
 set<T> out;
 long raw=0;
 for(auto a:U){
  if(norm(a)>2*(n-1)/3+1)break;
  for(auto b:U){
   if(norm(a)+norm(b)>4*(n-1)/3+2)break;
   swap(b[1],b[2]); // the shared label assigned index zero
   T L{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
   int g=gd(L);assert(g>0);
   for(int&z:L)z/=g;
   sort(L.begin(),L.end());
   if(L[1]<0){for(int&z:L)z=-z;swap(L[0],L[2]);}
   auto[p,q,r]=L;
   if(p==q||q==r||p==-q||p==-r||p+r==2*q)continue;
   ++raw;
   out.insert(L);
  }
 }
 cerr<<n<<" raw "<<raw<<" distinct "<<out.size()<<"\n";
 return out;
}

const int B=65536;
int cost[3][2*B],tag[3][2*B],serial;
vector<int> hits[3];
// Distances to the three diagonals in the unrestricted reflection graph.
int stein(T v, int budget){
 ++serial;
 for(int i=0;i<3;i++){
  auto &q=hits[i];q.clear();
  q.push_back(v[i]);tag[i][v[i]+B]=serial;cost[i][v[i]+B]=0;
  for(int j=0;j<(int)q.size();j++){
   int a=q[j], d=cost[i][a+B];
   if(d>=budget)break;
   for(int s:{0,v[0],v[1],v[2]}){
    int x=2*s-a;
    assert(abs(x)<B);
    if(tag[i][x+B]==serial)continue;
    tag[i][x+B]=serial;cost[i][x+B]=d+1;q.push_back(x);
   }
  }
  for(int j=i+1;j<3;j++)
   if(tag[i][v[j]+B]!=serial)return budget+1;
 }
 int low=budget+1;
 for(int x:hits[0]){
  int u=x+B;
  if(tag[1][u]==serial&&tag[2][u]==serial)low=min(low,cost[0][u]+cost[1][u]+cost[2][u]);
 }
 return low;
}
// Coordinates are doubled odd integers.  Active cells obey the partner rules.
constexpr int N=24, m=16, OFF=131072;
thread_local int L[4];
constexpr int TGT[4]={18,17,17,17};
thread_local int mark[2*OFF],yes[64],ny,no[256],nn;
constexpr int masks[]={7,11,13,14,3,5,9}; // ordinary or p/q/r only
thread_local long long nodes, leaves;
int nb(int x,int i){return 2*L[i]-x;}
bool add(int x,int b){
 assert(abs(x)<OFF);
 int &v=mark[OFF+x];
 if(v)return v==b;
 if(b<0){assert(nn<250);no[nn++]=x;}
 else {if(ny==N)return false;yes[ny++]=x;}
 v=b;return true;
}
void undo(int y,int n){
 while(ny>y)mark[OFF+yes[--ny]]=0;
 while(nn>n) mark[OFF+no[--nn]]=0;
}
int get(int x){assert(abs(x)<OFF);return mark[OFF+x];}
// A point with two partners must be present, by saturation of all six gaps.
bool closure(int start){
 while(start<ny){
  int x=yes[start++];
  for(int i=0;i<4;++i){
   int z=nb(x,i);
   if(get(z)>0)continue;
   for(int j=0;j<4;++j)if(j!=i&&get(nb(z,j))>0){
    if(!add(z,1))return false;
    break;
   }
  }
 }
 return true;
}
// Branch only on complete partner masks. A closed smaller component cannot extend.
bool dfs(int start=0){
 ++nodes;

 while(true){
  if(!closure(start))return false;
  start=ny;
  int counts[4]={0,0,0,0},mi=INT_MAX,rare=0;
  int hits[N],miss[N];
  for(int j=0;j<ny;j++){
   int x=yes[j],a=0,b=0;mi=min(mi,x);
   for(int i=0;i<4;i++){
    int u=get(nb(x,i));
    if(u==1){a|=1<<i;counts[i]++;}
    if(u==-1||(!u&&ny==N))b|=1<<i;
   }
   hits[j]=a;miss[j]=b;
  }
  for(int i=0;i<4;i++)if(counts[i]>TGT[i])return false;

  for(int j=0;j<ny;j++){
   if(hits[j]+miss[j]!=15)continue;
   int s=hits[j];
   if(__builtin_popcount(s)==3)continue;
   if(!(s==3||s==5||s==9)||(rare&s&14)||(s==3&&mi!=yes[j]))return false;
   rare|=s;
  }
  int best=20,sel=-1,opts[7];
  bool propagate=false;
  for(int j=0;j<ny;j++){
   int a=hits[j],b=miss[j];
   if(a+b==15)continue;
   int x=yes[j],num=0,tmp[7],common=15,positive=0;
   for(int i=0;i<4;i++)if(counts[i]==TGT[i]&&!(a>>i&1))b|=1<<i;
   for(int s:masks){
    if((s&a)!=a||(s&b))continue;
    if((s==3||s==5||s==9)&&((s&rare&14)||(s==3&&x!=mi)))continue;
    if(ny+__builtin_popcount(s^a)>N)continue;
    tmp[num++]=s;common&=s;positive|=s;
   }
   if(!num)return false;
   int forced=(common|(~positive&15))&~(a|miss[j]);
   if(forced){
    for(int i=0;i<4;i++)if((forced>>i)&1)if(!add(nb(x,i),(common>>i&1)?1:-1))return false;
    propagate=true;break;
   }
   if(num<best){sel=x;best=num;copy(tmp,tmp+num,opts);}
  }
  if(propagate)continue;
  if(best==20){
   if(ny!=N)return false;
   for(int i=0;i<4;i++)if(counts[i]!=TGT[i])return false;
   leaves++;
   map<int,int> delta;
   for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(++delta[abs(yes[i]-yes[j])]>11)return false;
   for(int j=0;j<ny;j++)cerr<<yes[j]<<" ";
   cerr<<"leaves "<<leaves<<"\n";return true;
  }
  int y=ny,n=nn;
  for(int j=0;j<best;++j){
   bool ok=true;
   for(int i=0;i<4;i++)if(!add(nb(sel,i),(opts[j]>>i&1)?1:-1)){ok=false;break;}
   if(ok&&dfs(y))return true;
   undo(y,n);

  }
  return false;
 }
}

int main(int argc,char**argv){
 const int workers=argc>1?stoi(argv[1]):1;
 assert(workers>=1&&workers<=8);
 auto all=triples(m+1);
 vector<pair<T,int>> pick;
 for (T t:all){
  int cost=stein(t,m);
  if(cost<=m)pick.push_back({t,cost});
 }
 cerr<<"surviving triples "<<pick.size()<<std::endl;
 vector<long long> totals(pick.size()),ends(pick.size());
 atomic<size_t> next(0);
 auto worker=[&]{
  while(true){
   size_t i=next.fetch_add(1);
   if(i>=pick.size())break;
   nodes=leaves=0;
   T t=pick[i].first;
   for(int j=1;j<=3;j++){L[j]=t[j-1];bool ok=add(L[j],1);assert(ok);}
   if(dfs()){
    cerr<<"candidate "<<t[0]<<' '<<t[1]<<' '<<t[2]<<"\n";
    abort();
   }
   totals[i]=nodes;
   ends[i]=leaves;
   undo(0,0);
  }
 };
 vector<thread> pool;
 for(int j=0;j<workers;j++)pool.emplace_back(worker);
 for(auto &t:pool)t.join();
 cout<<"p,q,r,stein,nodes,full_masks\n";
 for(size_t i=0;i<pick.size();i++){
  auto [a,h]=pick[i];
  cout<<a[0]<<','<<a[1]<<','<<a[2]<<','<<h<<','<<totals[i]<<','<<ends[i]<<"\n";
 }
 cerr<<"nodes "<<accumulate(totals.begin(),totals.end(),0LL)<<" full "<<accumulate(ends.begin(),ends.end(),0LL)<<" counterexamples 0\n";
}
