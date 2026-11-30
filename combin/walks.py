from collections import Counter,defaultdict
from math import isqrt,sqrt
import json
records={}
def record(i,d):records['A'+i]=d
steps=[(1,0),(-1,0),(0,1),(0,-1)]
def lattice(dim,N):
 origin=(0,)*dim;first=(1,)+(0,)*(dim-1)
 seen={origin,first}; h=defaultdict(Counter)
 def walk(v,n,t,forced):
  opts=[]
  for j in range(dim):
   for s in [-1,1]:
    w=list(v);w[j]+=s;w=tuple(w)
    if w not in seen:opts.append(w)
  row=h[n];row['walks']+=1;row['sq']+=sum(x*x for x in v);row['taxi']+=sum(map(abs,v))
  if not opts and not forced and t==n-isqrt(4*n+1)-2:row['trap']+=1
  if n==N:return
  for w in opts:
   seen.add(w);walk(w,n+1,t+(len(opts)==2),forced or len(opts)==1);seen.remove(w)
 walk(first,1,0,False)
 return h
for dim,N in [(2,13),(3,9)]:
 h=lattice(dim,N)
 for i,k,begin in ([('078797','sq',1),('078798','taxi',1),('078527','trap',7)] if dim==2 else [('078605','sq',1)]):
  record(i,dict(method='DFS of all walks with prescribed first step; '+k,first=begin,last=N,values=[h[n][k] for n in range(begin,N+1)]))
def regular(id,initial,neighbors,nmax):
 seen={initial};hist=[0]*(nmax+1)
 def walk(v,n):
  hist[n]+=1
  if n<nmax:
   for w in neighbors(v):
    if w not in seen:
     seen.add(w);walk(w,n+1);seen.remove(w)
 walk(initial,0);record(id,dict(method='Exhaustive self-avoiding walk DFS on explicit infinite graph',first=0,last=nmax,values=hist))
regular('001668',(0,0),lambda v:[(v[0]-1,v[1]),(v[0]+1,v[1]),(v[0],v[1]+(1 if sum(v)%2==0 else -1))],16)
def truncated(v):
 x,y,z=v
 dx,dy=[(1,0),(0,1),(-1,0),(0,-1)][z]
 return [(x,y,(z+1)%4),(x,y,(z-1)%4),(x+dx,y+dy,(z+2)%4)]
regular('249565',(0,0,0),truncated,16)
for i,rule in [('060897',lambda x,y:x*y>=0),('060898',lambda x,y:x<=0 or y>=0)]:
 h={(0,0):1};vals=[1]
 for n in range(1,61):
  h2=Counter()
  for (x,y),v in h.items():
   for dx,dy in steps:
    a,b=x+dx,y+dy
    if rule(a,b):h2[a,b]+=v
  h=h2;vals.append(sum(h.values()))
 record(i,dict(method='Lattice walk endpoint-state dynamic programming, including unrestricted vertex revisits',first=0,last=60,values=vals))
print(json.dumps(records,indent=1))
