"""Exhaustive verification of continuation values and pre-move safety.

Each bit denotes one physical link, shared by all of its directions. The
oracle builds its own incidence, transitions and Floyd-Warshall matrices.
Only the strategy under test receives the project's Graph and Network.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import inf, lcm
from multiprocessing import get_context
from pathlib import Path


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def subsets(mask):
    """Yield every subset of a nonnegative physical-link mask, including 0."""
    if type(mask) is not int or mask < 0:
        raise ValueError("invalid mask")
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


@lru_cache(maxsize=16384)
def _extensions(full, opened, closed):
    if opened & closed or (opened | closed) & ~full:
        raise ValueError("invalid or inconsistent masks")
    unknown = full ^ opened ^ closed
    return tuple(opened | x for x in subsets(unknown))


def _floyd(n, arcs, open_links):
    d = [[inf]*n for _ in range(n)]
    for u in range(n):
        d[u][u] = 0
    for e in open_links:
        for u,v,w in arcs[e]:
            d[u][v] = min(d[u][v], w)
    for row in range(n):
        for u in range(n):
            if d[u][row] == inf:
                continue
            for v in range(n):
                if d[row][v] != inf:
                    d[u][v] = min(d[u][v], d[u][row] + d[row][v])
    return d


class Atlas:
    """A small graph's entire completion table, in integer internal units."""
    def __init__(self, n, edges, flags):
        self.n, self.m = n, len(edges)
        if self.m > 12 or self.m != len(flags):
            raise ValueError("expected at most twelve links with direction flags")
        self.full = (1 << self.m) - 1
        self.scale = lcm(*(w.denominator for _,_,w in edges))
        self.incident = [0]*n
        self.moves = []
        arcs = []
        for i,((u,v,length), (forward,reverse)) in enumerate(zip(edges, flags)):
            self.incident[u] |= 1 << i
            self.incident[v] |= 1 << i
            cost = int(length*self.scale)
            if cost <= 0:
                raise ValueError("invalid length")
            steps = []
            if forward:
                steps.append((u,v,cost))
            if reverse:
                steps.append((v,u,cost))
            arcs.append(steps)
            self.moves.append({a:(b,w) for a,b,w in steps})
        self.ids = [tuple(i for i in range(self.m) if k & (1 << i))
                    for k in range(self.full+1)]
        self.dist = [_floyd(n,arcs,ids) for ids in self.ids]

    def move(self, pos, e):
        require(type(e) is int and 0 <= e < self.m, "invalid link")
        require(pos in self.moves[e], "link has wrong direction or start")
        return self.moves[e][pos]

    def worst(self, s,t,v,spent,opened,closed):
        """Return true worst excess, worst ratio, feasible and stranded counts."""
        if s == t or type(spent) is not int:
            raise ValueError("expected distinct terminals and scaled integer spend")
        worlds = _extensions(self.full,opened,closed)
        if self.dist[opened][s][v] > spent:
            raise ValueError("no verified approach within spend")
        excess, num, den, feasible, stranded = 0, 1, 1, 0, 0
        for k in worlds:
            d = self.dist[k]
            opt = d[s][t]
            if opt == inf:
                continue
            feasible += 1
            if d[v][t] == inf:
                stranded += 1
                continue
            total = spent + d[v][t]
            if total-opt > excess:
                excess = total-opt
            if total*den > num*opt:
                num,den = total,opt
        if not feasible:
            raise ValueError("no feasible completion")
        if stranded:
            return inf,inf,feasible,stranded
        return excess,Fraction(num,den),feasible,0


def explain(atlas,s,t,v,spent,opened,closed,path):
    """Check a witness path and realize its claimed score in O union P."""
    require(type(path) is tuple, "expected a tuple of physical links")
    approach = atlas.dist[opened][v]
    vertices = {s}
    contact = approach[s]
    pos, length, kept = s, 0, opened
    for e in path:
        pos,cost = atlas.move(pos,e)
        require(not closed & (1 << e), "witness crosses a closed link")
        require(pos not in vertices, "witness contains a cycle")
        vertices.add(pos)
        kept |= 1 << e
        length += cost
        if approach[pos] != inf:
            contact = min(contact,approach[pos]-length)
    require(pos == t and length > 0, "witness does not join the terminals")
    d = atlas.dist[kept]
    require(d[s][t] <= length, "witness completion infeasible")
    if contact == inf:
        require(d[v][t] == inf, "avoiding path did not strand the traveller")
        return inf,inf
    excess = spent + contact
    return excess, Fraction(length+excess,length)


def _verify_state(evaluate,net,a,s,t,v,w,o,c,counts):
    extra,ratio,feasible,stranded = a.worst(s,t,v,w,o,c)
    counts["prefixes"] += 1
    counts["completion_checks"] += feasible
    counts["stranded_completions"] += stranded
    counts["unsafe"] += bool(stranded)
    counts["positive_finite_excess"] += 0 < extra < inf
    for name,ref,i in (("arrival",inf if stranded else 0,0),
                       ("excess",extra,0),("ratio",ratio,1)):
        result = evaluate(net,s,t,v,w,a.ids[o],a.ids[c],objective=name)
        value,path = result.value,result.path
        require(value == inf or type(value) in (int,Fraction), "inexact value")
        require(value == ref, (name,s,t,v,w,o,c,ref,value))
        counts["evaluations"] += 1
        if name == "arrival" and not stranded:
            require(path == (), "successful arrival test returned an avoiding path")
            continue
        prices = explain(a,s,t,v,w,o,c,path)
        require(prices[i] == ref, ("path score",name,ref,prices,path))
        k = o
        for e in path:
            k |= 1 << e
        # Close every other unobserved physical link. Test the resulting
        # actual continuation independently of prices computed on the path.
        actual = a.worst(s,t,v,w,k,a.full ^ k)
        require(actual[i] == ref, ("bad completion witness",name,ref,actual,path))
        counts["witnesses"] += 1


class Trial:
    """Chronological callback world verifying each commitment before arrival."""
    def __init__(self, atlas, s,t,world,objective,limit, *, shortest=True):
        self.a, self.s, self.t, self.world = atlas, s, t, world
        self.pos, self.seen, self.cost = s, 0, 0
        self.objective, self.limit = objective, limit
        self.shortest = shortest
        self.steps, self.queries = [], []
        self.tried_worlds = 0
        self.move_bound = ((atlas.full ^ world).bit_count()+1)*(atlas.n-1)
        require(atlas.dist[world][s][t] < inf, "infeasible trial")

    def local(self):
        incident = self.a.incident[self.pos]
        self.seen |= incident
        return frozenset(self.a.ids[incident & ~self.world])

    def check(self, e):
        require(self.pos != self.t, "query after arrival")
        require(not self.a.incident[self.pos] & ~self.seen, "missing incident disclosure")
        require(type(e) is int and 0 <= e < self.a.m, "invalid query")
        bit = 1 << e
        require(not (self.seen | self.a.incident[self.pos]) & bit,
                "remote check of an incident or previously observed link")
        self.seen |= bit
        self.queries.append((len(self.steps),self.pos,e))
        return bool(self.world & bit)

    def step(self, e):
        require(self.pos != self.t, "step after arrival")
        require(not self.a.incident[self.pos] & ~self.seen, "missing incident disclosure")
        v,cost = self.a.move(self.pos,e)
        require(self.seen & self.world & (1 << e), "unknown or closed step")
        require(len(self.steps) < self.move_bound, "step bound exceeded")
        o,c = self.seen & self.world, self.seen & ~self.world
        if self.shortest:
            d = self.a.dist[self.a.full ^ c]
            require(d[v][self.t] != inf and
                    cost+d[v][self.t] == d[self.pos][self.t], "nonshortest step")
        # No free disclosure at v until this check succeeds.
        extra,ratio,n,bad = self.a.worst(self.s,self.t,v,self.cost+cost,o,c)
        require(not bad, "a consistent completion can strand the traveller")
        if self.objective == "excess":
            require(extra <= self.limit, "excess limit violated in a completion")
        if self.objective == "ratio":
            require(ratio <= self.limit, "ratio limit violated in a completion")
        self.tried_worlds += n
        self.steps.append(e)
        self.pos, self.cost = v, self.cost+cost

    def finish(self, cost):
        require(self.pos == self.t, "did not reach destination")
        require(type(cost) is int and cost == self.cost, "incorrect distance")
        require(len(self.queries) <= self.a.m, "too many queries")
        opt = self.a.dist[self.world][self.s][self.t]
        require(cost >= opt, "walk shorter than offline optimum")
        if self.objective == "ratio":
            require(cost <= opt*self.limit, "actual ratio over limit")
        if self.objective == "excess":
            require(cost <= opt+self.limit, "actual excess over limit")


RUNS = (("arrival",None), ("excess",0), ("excess",2),
        ("ratio",1), ("ratio",Fraction(5,4)), ("ratio",2))


def sweep(n, edges, flags):
    """Cross-check every three-way disclosure and every feasible actual run."""
    from ctp.graph import Graph
    from ctp.guarantee import evaluate, travel
    from ctp.mandatory import Network

    a = Atlas(n,edges,flags)
    net = Network(Graph(n,edges),flags)
    require(a.scale == net.graph.scale, "wrong integer distance scale")
    pairs = tuple(permutations(range(n),2))
    count = Counter(graphs=1,physical_worlds=a.full+1)
    # A, B and their complement represent verified open, verified closed and
    # unknown physical links. These are abstract input states, including some
    # that a particular travel policy would never encounter.
    for o in range(a.full+1):
        for c in subsets(a.full ^ o):
            count["disclosures"] += 1
            d = a.dist[a.full ^ c]
            for s,t in pairs:
                if d[s][t] == inf:
                    continue
                count["feasible_disclosure_pairs"] += 1
                for v,w in enumerate(a.dist[o][s]):
                    if w != inf:
                        _verify_state(evaluate,net,a,s,t,v,w,o,c,count)
    require(count["disclosures"] == 3**a.m, "missing disclosure")
    for world,d in enumerate(a.dist):
        for s,t in pairs:
            if d[s][t] == inf:
                continue
            count["feasible_world_pairs"] += 1
            for obj,lim in RUNS:
                run = Trial(a,s,t,world,obj,lim)
                cost = travel(net,s,t,run.local,run.step,run.check,
                              objective=obj,limit=lim)
                run.finish(cost)
                count["journeys"] += 1
                count["moves"] += len(run.steps)
                count["queries"] += len(run.queries)
                count["online_world_checks"] += run.tried_worlds
                count["longer_than_optimum"] += cost > d[s][t]
                count["queries_after_moving"] += sum(i > 0 for i,_,_ in run.queries)
                count["two_or_more_closed"] += (a.full ^ world).bit_count() >= 2
    require(count["journeys"] == len(RUNS)*count["feasible_world_pairs"],
            "missing journeys")
    require(count["evaluations"] == 3*count["prefixes"], "missing state tests")
    require(count["witnesses"] == 2*count["prefixes"]+count["unsafe"],
            "missing certificate tests")
    return count


SLOTS = {"simple4": (4,tuple(combinations(range(4),2))),
         "parallel3": (3,((0,1),(0,1),(1,2),(1,2),(0,2)))}
FLAGS = ((0,0),(1,0),(0,1),(1,1))
FIXED = {
    "rational5": (5, [(0,1,Fraction(1,3)), (0,2,Fraction(5,6)),
                      (1,2,Fraction(1,4)), (1,3,Fraction(7,6)),
                      (2,3,Fraction(1,2)), (2,4,3), (3,4,Fraction(10,3)),
                      (0,4,Fraction(19,6))],
                  [(1,1),(0,1),(1,0),(1,1),(1,0),(1,1),(1,0),(1,0)]),
    "distinct5": (5, [(0,1,1),(0,2,1),(0,3,1),(1,2,3),
                      (1,3,6),(2,4,1),(3,4,19)], [(1,0)]*7),
}


def _cases():
    for name, (n,slots) in SLOTS.items():
        for choices in product(FLAGS,repeat=len(slots)):
            edges = [(u,v,1+i%3) for i,(u,v) in enumerate(slots)
                     if choices[i] != (0,0)]
            yield name, (n, edges, [x for x in choices if x != (0,0)])
    yield from FIXED.items()


def _verify(case):
    name, data = case
    try:
        return name, sweep(*data)
    except Exception as exc:
        raise AssertionError((name,data)) from exc


def collect(jobs=1):
    if type(jobs) is not int or jobs < 1:
        raise ValueError("jobs must be a positive integer")
    totals = {name:Counter() for name in (*SLOTS,*FIXED)}
    if jobs == 1:
        for name, counts in map(_verify,_cases()):
            totals[name].update(counts)
    else:
        with ProcessPoolExecutor(jobs,mp_context=get_context("spawn")) as pool:
            for name, counts in pool.map(_verify,_cases(),chunksize=4):
                totals[name].update(counts)
    for name,(_,slots) in SLOTS.items():
        k = len(slots)
        require(totals[name]["graphs"] == 4**k, "missing graphs")
        require(totals[name]["disclosures"] == 10**k, "missing status sets")
        require(totals[name]["physical_worlds"] == 7**k, "missing worlds")
    for name in FIXED:
        require(totals[name]["graphs"] == 1, "missing fixed graph")
    aggregate = Counter()
    for counts in totals.values():
        aggregate.update(counts)
    return {"families":totals, "total":aggregate,
            "runs":[[obj,str(lim) if lim is not None else None] for obj,lim in RUNS]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--output",type=Path)
    args = p.parse_args()
    report = json.dumps(collect(args.jobs),indent=2,sort_keys=True)+"\n"
    if args.output:
        args.output.write_text(report,encoding="utf-8")
    print(report,end="")


if __name__ == "__main__":
    main()
