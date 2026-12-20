"""Exact tests of both set-cover constructions for shared information.

Build simple bipartite unit graphs. Delete each edge explicitly and derive
all inclusion-minimal report sets by a dominance search over distance and
the set of paid edges. No chain compression or optimization library is used.
"""
from collections import deque
from fractions import Fraction
from itertools import combinations_with_replacement
import json


def check(ok,reason):
    if not ok:
        raise ValueError(reason)


class Roads:
    def __init__(self,r,sets,g):
        self.r,self.sets,self.g=r,sets,g
        self.adj,self.edge=[],{}
        self.sources=[self.vertex() for _ in range(r)]
        self.targets=[self.vertex() for _ in range(r if g==1 else 1)]
        self.sites=self.sources+self.targets
        self.hubs=[self.vertex() for _ in sets]
        self.gates=[]
        self.arm=2
        for h in self.hubs:
            for t in self.targets:
                self.link(h,t)

    def vertex(self):
        self.adj.append([])
        return len(self.adj)-1

    def link(self,u,v):
        check(u!=v and (u,v) not in self.edge,"loop or duplicate")
        i=len(self.edge)//2
        self.adj[u].append((v,i))
        self.adj[v].append((u,i))
        self.edge[u,v]=self.edge[v,u]=i

    def arm_to(self,u,v):
        for j in range(self.arm//2):
            z=v if j+1==self.arm//2 else self.vertex()
            for _ in range(2):
                x=self.vertex()
                self.link(u,x)
                self.link(x,z)
            u=z


def graph(r,sets,g):
    check(type(g) is Fraction and 1<=g<3 and r>0,"invalid ratio or order")
    check(all(set() < s <= set(range(r)) for s in sets),"invalid set")
    roads=Roads(r,sets,g)
    shared=[roads.vertex() for _ in range(2 if g==1 else 1)]
    if g>1:
        a=2
        while 3*a+1<=g*(a+1) or a+3>g*(a+1):
            a+=2
        roads.arm=a
    for i in roads.sources:
        available=[h for s,h in zip(sets,roads.hubs) if i in s]
        check(len(available)>=2,"duplicate sets to ensure two choices per item")
        if g==1:
            roads.gates.append([roads.vertex(),roads.vertex()])
            for x in roads.gates[i]:
                roads.link(i,x)
                for z in available+shared:
                    roads.link(x,z)
        else:
            for z in available+shared:
                roads.arm_to(i,z)
    return roads


def distances(data,t):
    ans=[]
    for skip in range(len(data.edge)//2+1):
        q=deque([t])
        row=[None]*len(data.adj)
        row[t]=0
        while q:
            x=q.popleft()
            for y,e in data.adj[x]:
                if e!=skip and row[y] is None:
                    row[y]=row[x]+1
                    q.append(y)
        check(None not in row,"disconnected after deletion")
        ans.append(row)
    return ans


def minimal(data,s,t,d):
    # Unit edges give nondecreasing distance in queue order. A seen subset
    # at this vertex is a cheaper or equal prefix for every extension.
    cap=data.g*d[-1][s]
    q=deque([(0,s,frozenset())])
    reached=[[] for _ in data.adj]
    while q:
        time,u,paid=q.popleft()
        if any(b<=paid for b in reached[u]):
            continue
        reached[u].append(paid)
        if u==t:
            continue
        for v,e in data.adj[u]:
            if time+1+d[-1][v]>cap:
                continue
            late=time+d[e][u]>data.g*d[e][s]
            q.append((time+1,v,paid|{e} if late else paid))
    return {b for b in reached[t] if not any(c<b for c in reached[t])}


def demand(data,s,t):
    if t in data.targets:
        return {frozenset([data.edge[h,t]]) for h,U in zip(data.hubs,data.sets)
                if s in data.targets or s in U}
    if data.g==1:
        return {frozenset([data.edge[x,t]]) for x in data.gates[t]}
    return {frozenset()}


def verify(data):
    count=0
    for t in data.sites:
        d=distances(data,t)
        check(all(d[-1][u]%2!=d[-1][v]%2 for u,v in data.edge),"not bipartite")
        for s in data.sites:
            if s==t:
                continue
            check(all(row[s]==d[-1][s] for row in d),"benchmark changed")
            check(minimal(data,s,t,d)==demand(data,s,t),"report families differ")
            count+=1
    return count


def main():
    results=[]
    for g in map(Fraction,("1","3/2","2","7/3")):
        cases=trips=deletions=0
        for r in range(1,4):
            family=[{i for i in range(r) if code>>i&1} for code in range(1,1<<r)]
            for size in range(2,5):
                for sets in combinations_with_replacement(family,size):
                    if min(sum(i in U for U in sets) for i in range(r))<2:
                        continue
                    data=graph(r,sets,g)
                    trips+=verify(data)
                    cases+=1
                    deletions+=len(data.sites)*(len(data.edge)//2)
        results.append(dict(ratio=str(g),graphs=cases,pairs=trips,
                            destination_deletions=deletions))
    print(json.dumps(results,indent=2))


if __name__=="__main__":
    main()
