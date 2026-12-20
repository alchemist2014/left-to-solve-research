"""Exact small-world checks for the parallel-routes manuscript.

The physical solver sees links, vertices, movement, local observations and
all still possible worlds. No route-order, depth or row lemmas enter it.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import lcm
from pathlib import Path
from random import Random

from ctp.parallel import Route, deterministic, randomized, replay


def need(condition,reason):
    if not condition:
        raise ValueError(reason)


def bits(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask-=b


class Physical:
    def __init__(self,rows,k):
        self.rows=rows=tuple(rows)
        self.k=k
        den=lcm(*(w.denominator for r in rows for w in r.lengths))
        adj=[[],[]]  # source 0, target 1
        incident=[[],[]]
        edges=[]
        for i,row in enumerate(rows):
            u=0
            for j,(w,q,rev) in enumerate(zip(row.lengths,row.prices,row.reversible,strict=True)):
                v=1
                if j+1<len(row.lengths):
                    v=len(adj)
                    adj.append([])
                    incident.append([])
                e=len(edges)
                edges.append(((i,j),q))
                incident[u].append(e)
                incident[v].append(e)
                adj[u].append((v,int(w*den),e))
                if rev:
                    adj[v].append((u,int(w*den),e))
                u=v
        worlds=[]
        distances=[]
        bad=[0]*len(edges)
        for f in range(min(k,len(edges))+1):
            for closed in combinations(range(len(edges)),f):
                queue=[(0,0)]
                seen=set()
                while queue:
                    d,u=heappop(queue)
                    if u in seen:
                        continue
                    if u==1:
                        for e in closed:
                            bad[e]|=1<<len(worlds)
                        worlds.append(frozenset(edges[e][0] for e in closed))
                        distances.append(d)
                        break
                    seen.add(u)
                    for v,w,e in adj[u]:
                        if e not in closed and v not in seen:
                            heappush(queue,(w+d,v))
        self.worlds=tuple(worlds)
        self.distances=tuple(distances)
        self.adj=adj
        self.bad=bad
        self.prices=[q for link,q in edges]
        self.den=den
        self.all=(1<<len(worlds))-1
        self.views=[]
        for ids in incident:
            masks=[self.all]
            for e in ids:
                masks=[child for old in masks for child in (old&bad[e],old&~bad[e]) if child]
            self.views.append(masks)

    def solve(self,factor,prior=None):
        """Minimax, or minimize the prior mean with hard limits on all worlds."""
        limits=tuple(int(factor*dist) for dist in self.distances)
        if prior is not None:
            need(set(prior)<=set(self.worlds) and all(p>=0 for p in prior.values())
                 and sum(prior.values())==1,"bad physical prior")
            masses=[prior.get(w,F(0)) for w in self.worlds]

        def combine(values):
            result=list(values)
            if None in result:
                return None
            return max(result) if prior is None else sum(result)

        @cache
        def cap(mask):
            return min(limits[i] for i in bits(mask))

        @cache
        def mass(mask):
            return F(1) if prior is None else sum((masses[i] for i in bits(mask)),F(0))

        def arrive(u,spent,mask,seen=0):
            if spent>cap(mask):
                return None
            if u==1:
                return F(0)
            # A return to a vertex with exactly the same information only
            # burns distance. Clear the visited set on every new disclosure.
            def branches():
                for part in self.views[u]:
                    child=mask&part
                    if child:
                        old=seen if child==mask else 0
                        yield choose(u,spent,child,old|(1<<u))
            return combine(branches())

        @cache
        def choose(u,spent,mask,seen):
            result=None
            for v,w,e in self.adj[u]:
                if not (seen>>v)&1 and not self.bad[e]&mask and spent+w<=cap(mask):
                    value=arrive(v,spent+w,mask,seen)
                    if value is not None and (result is None or value<result):
                        result=value
                        if not result:
                            return result
            for e,bad in enumerate(self.bad):
                left,right=mask&bad,mask&~bad
                if left and right:
                    fee=self.prices[e]*mass(mask)
                    if result is not None and fee>=result:
                        continue
                    value=combine((choose(u,spent,left,1<<u),choose(u,spent,right,1<<u)))
                    if value is not None and (result is None or fee+value<result):
                        result=fee+value
                        if not result:
                            break
            return result
        result=arrive(0,0,self.all)
        need(result is not None,"cannot reach target even with all checks")
        count=choose.cache_info().currsize
        for f in (cap,mass,choose):
            f.cache_clear()
        return result,count


def check_trip(g,world,d,trip,factor):
    elapsed,price=F(0),F(0)
    u=(-1,0)
    def valid(i,j):
        return (type(i) is int and 0<=i<len(g.rows) and type(j) is int and
                0<=j<len(g.rows[i].lengths))
    need(valid(trip.route,0),"invalid final route")
    for at,(i,j,step) in enumerate(trip.steps):
        need(valid(i,j) and type(step) is int,"invalid physical step")
        row=g.rows[i]
        need((i,j) not in world and step in (1,-1),"invalid walk")
        if step==1:
            need((i,j)==u or (j==0 and u==(-1,0)),"nonincident forward step")
            u=i,j+1
            need(j+1<len(row.lengths) or at==len(trip.steps)-1,"travel after arrival")
        else:
            need((i,j+1)==u and row.reversible[j],"illegal reverse step")
            u=(i,j) if j else (-1,0)
        elapsed+=row.lengths[j]
    need(u==(trip.route,len(g.rows[trip.route].lengths)) and
         trip.distance==elapsed and elapsed*g.den<=factor*d,"wrong finish")
    for i,j in trip.queries:
        need(valid(i,j) and j>0,"invalid paid check")
        price+=g.rows[i].prices[j]
    need(len(set(trip.queries))==len(trip.queries) and price==trip.cost,"wrong price")


def check_plan(g,plan,*,compare_general=True):
    need(plan.rows==g.rows and plan.k==g.k,"wrong input")
    value,count=g.solve(plan.factor)
    need(value==plan.value,"different deterministic optimum")
    other=(deterministic(g.rows,g.k,plan.factor,general=True)
           if compare_general else plan)
    need(other.value==value,"record game does not match physical optimum")
    trips=0
    for candidate in [plan,other] if compare_general else [plan]:
        worst=F(0)
        for world,dist in zip(g.worlds,g.distances):
            trip=replay(candidate,world)
            check_trip(g,world,dist,trip,plan.factor)
            worst=max(worst,trip.cost)
            trips+=1
        need(worst==value,"wrong worst price")
    return dict(cases=1,states=count,replays=trips)


class Draw(Exception):
    pass


class Tape:
    def __init__(self,path):
        self.path=iter(path)

    def randrange(self,n):
        if n==1:
            return 0
        a=next(self.path,None)
        if a is None:
            raise Draw(n)
        need(0<=a<n,"bad tape index")
        return a

    def shuffle(self,seq):
        for end in range(len(seq)-1,0,-1):
            i=self.randrange(end+1)
            seq[i],seq[end]=seq[end],seq[i]


def tapes(policy,world):
    """Branch through all positive-probability random integers in replay."""
    work=[((),F(1))]
    while work:
        path,mass=work.pop()
        try:
            yield replay(policy,world,Tape(path)),mass
        except Draw as choice:
            n=choice.args[0]
            need(0<n<=50000,"full tape expansion too large")
            work.extend((path+(j,),mass/n) for j in range(n))


def lift(rows,ids,prob):
    if not ids:
        yield frozenset(),prob
        return
    i,*tail=ids
    weights=rows[i].prices
    total=sum(weights[1:])
    cells=([(j,weights[j]/total) for j in range(1,len(weights)) if weights[j]]
           if total else [(0,F(1))])
    for rest,p in lift(rows,tail,prob):
        for j,w in cells:
            yield rest|{(i,j)},p*w


def check_law(rows,labels,group,h):
    """Verify each local bound using all labelled orders and adversaries."""
    types,law=group.types,group.law
    need(h==group.cap and sorted(i for part in types for i in part)==sorted(labels)
         and all(types),"invalid group")
    need(all(type(p) is F and p>0 for a in (law.orders,law.worlds) for _,p in a)
         and all(sum(p for _,p in a)==1 for a in (law.orders,law.worlds)),"bad law mass")
    counts=tuple(map(len,types))
    lengths=range(len(types))
    orders=Counter()
    for word,p in law.orders:
        need(len(word)==len(labels) and all(word.count(i)==counts[i] for i in lengths),
             "invalid type order")
        versions=list(product(*(permutations(part) for part in types)))
        for permutation in versions:
            stacks=[iter(v) for v in permutation]
            orders[tuple(next(stacks[i]) for i in word)]+=p/len(versions)
    worlds=Counter()
    for f,p in law.worlds:
        need(len(f)==len(types) and all(type(v) is int and 0<=v<=n for v,n in zip(f,counts))
             and sum(f)<=min(h,len(labels)-1),"infeasible row prior")
        options=[list(combinations(row,n)) for row,n in zip(types,f)]
        mass=p
        for choices in options:
            mass/=len(choices)
        for subset in product(*options):
            worlds[frozenset(i for x in subset for i in x)]+=mass
    costs={}
    for i in labels:
        # Average the price through a random mark in natural cell order.
        fees=rows[i].prices[1:]
        q=sum(fees,F(0))
        cost=sum(a*sum(fees[:j+1]) for j,a in enumerate(fees))/q if q else F(0)
        costs[i]=(q,cost)

    def evaluate(order,bad):
        result=F(0)
        for i in order[:h]:
            result+=costs[i][i in bad]
            if i not in bad:
                break
        return result

    low=min(sum(p*evaluate(order,bad) for bad,p in worlds.items())
            for order in permutations(labels))
    high=max(sum(p*evaluate(order,bad) for order,p in orders.items())
             for n in range(min(h,len(labels)-1)+1) for bad in combinations(labels,n))
    need(low==law.value==high,"order game is not at equilibrium")
    return worlds


def prior_for(g,policy):
    rows=g.rows
    cap=min(g.k,len(rows)-1)
    need(policy.rows==rows and policy.k==g.k and
         0<=policy.worst<len(policy.groups),"wrong search evidence")
    lengths=[sum(r.lengths) for r in rows]
    prefix=[]
    values=[]
    previous=0
    prior=Counter()
    for j,group in enumerate(policy.groups):
        need(len(prefix)<=cap and len(prefix)<len(rows),"unreachable group")
        d=min(v for v in lengths if v>previous)
        labels=[a for a,v in enumerate(lengths) if v==d]
        previous=d
        cases=check_law(rows,labels,group,cap-len(prefix))
        penalty=F(0)
        for i in prefix:
            fees=rows[i].prices[1:]
            q=sum(fees)
            if q:
                penalty+=sum(a*sum(fees[:t+1]) for t,a in enumerate(fees))/q
        values.append(group.law.value+penalty)
        if j==policy.worst:
            for subset,p in cases.items():
                for world,w in lift(rows,prefix+sorted(subset),p):
                    prior[world]+=w
        prefix.extend(labels)
    need(len(prefix)>cap and max(values)==policy.value==values[policy.worst],
         "missing group or wrong maximum")
    return prior


def check_randomized(g,policy):
    prior=prior_for(g,policy)
    low,states=g.solve(1,prior)
    need(low==policy.value,"physical strategies beat claimed game value")
    high=F(-1)
    leaves=0
    for world,dist in zip(g.worlds,g.distances):
        prob=fee=F(0)
        for trip,p in tapes(policy,world):
            check_trip(g,world,dist,trip,1)
            fee+=p*trip.cost
            prob+=p
            leaves+=1
        need(prob==1,"lost mass in replay")
        high=max(high,fee)
    need(high==low,"different upper and lower physical prices")
    return dict(worlds=len(g.worlds),games=1,states=states,leaves=leaves,prior=len(prior))


FACTORS=(1,F(6,5),F(3,2),2)


def panels(full):
    two=[Route([1],[9])]
    for a,b,rev,q in product((1,2),(1,2),(False,True),(0,1,3)):
        two.append(Route((a,b),(9,q),(rev,False)))
    three=[Route((1,1,1),(9,a,b),(rev,True,True))
           for a,b,rev in product((1,3),(1,3),(False,True))]

    def panel(choices):
        return [x for n in (2,3) for x in combinations_with_replacement(choices,n)]

    rng=Random(10531)
    extra=[]
    while len(extra)<(120 if full else 8):
        sizes=[rng.randint(1,3) for _ in range(rng.randint(2,4))]
        if sum(sizes)>8:
            continue
        rows=[]
        for n in sizes:
            rows.append(Route([rng.randint(1,3) for _ in range(n)],
                              [9]+[rng.randint(0,2) for _ in range(n-1)],
                              [bool(rng.randint(0,1)) for _ in range(n)]))
        extra.append(tuple(rows))
    return dict(two_link=panel(two if full else two[:4]),three_link=panel(three if full else three[:3]),
                mixed=extra)


def audit(batch):
    records,random=Counter(),Counter()
    for rows in batch:
        for k in (*range(len(rows)),sum(r.m for r in rows)):
            graph=Physical(rows,k)
            try:
                for factor in FACTORS:
                    records.update(check_plan(graph,deterministic(rows,k,factor)))
                random.update(check_randomized(graph,randomized(rows,k)))
            except Exception as err:
                raise RuntimeError((rows,k,factor)) from err
    return dict(records=records,randomized=random)


def study(full,jobs):
    from concurrent.futures import ProcessPoolExecutor
    from multiprocessing import get_context
    families=panels(full)
    stats=dict(full=full,factors=list(map(str,FACTORS)),mixed_seed=10531,families={})
    with ProcessPoolExecutor(jobs,mp_context=get_context("spawn")) as pool:
        for name,rows in families.items():
            # Small batches keep the most expensive instances distributed.
            batches=[rows[i:i+5] for i in range(0,len(rows),5)]
            total=dict(layouts=len(rows),records=Counter(),randomized=Counter())
            for j,result in enumerate(pool.map(audit,batches),1):
                for arm,counter in result.items():
                    total[arm].update(counter)
                if j%100==0:
                    print(name,j,len(batches),flush=True)
            stats["families"][name]=total
            print(name,total,flush=True)
    return stats


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full",action="store_true")
    cli.add_argument("--jobs",type=int,choices=range(1,13),default=1)
    cli.add_argument("--output",type=Path)
    args=cli.parse_args()
    data=study(args.full,args.jobs)
    if args.output:
        args.output.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
