"""Search for a common list and a lower bound over all road paths.

The inferred tolls need not be an exact optimizer dual. To certify a lower
bound, find the cheapest admissible route under each trip's own positive
integer tolls. Debit each chain's worst overpayment once, then round up.
"""
from collections import defaultdict
from dataclasses import dataclass
from time import monotonic

from .model import Options,require

DEN = 10**7


def reduce_book(book):
    """Keep the antichain of componentwise minimal activation vectors."""
    result = {}
    for i,family in book.items():
        unique = set(tuple(sorted(map(tuple,p))) for p in family)
        paths = []
        for p in sorted(unique, key=lambda p:(sum(q for a,q in p),p)):
            took = dict(p)
            require(len(took)==len(p) and all(q>0 for a,q in p),"bad route")
            if not any(all(took.get(a,0)>=q for a,q in r) for r in paths):
                paths.append(p)
        require(paths,"missing route")
        result[i] = sorted(paths)
    return result


def charges(p,tolls):
    level = dict(p)
    return sum(w for a,k,w in tolls if level.get(a,0)>=k)


def penalty(table,cap,den,tolls):
    """Sum of worst excess per chain, in scaled integer units."""
    require(type(den) is int and den>0,"bad denominator")
    sums = defaultdict(int)
    for a,k,w in tolls:
        require(type(w) is int and w>0,"invalid price")
        sums[a,k] += w
    events = sorted(sums)
    values = [sums[a,k] for a,k in events]
    m = Options(table, [[pair] for pair in events], cap)
    return sum(max([0]+[sum(values[r] for r in st.rows) - den*st.cost
                         for st in states]) for states in m.by_chain.values())


def bound(table,cap,proof):
    """Arithmetic only. Claims must separately pass exact route pricing."""
    den = proof["den"]
    claims = proof["claims"]
    fees = penalty(table,cap,den,[x for _,_,_,tolls in claims for x in tolls])
    return (sum(v for _,_,v,_ in claims)-fees + den-1)//den


def clip(pool,table,cap,proof,*,skip=()):
    """Reduce all cumulative prices on overloaded chains and reprice.

    The fallback penalty proof works even with overpayment. Reducing the
    charge on these few chains can improve it, since an expensive detour
    may remain more expensive than the cheapest route after repricing.
    All unchanged claims supplied here must already have exact minima.
    """
    den = proof["den"]
    sums = defaultdict(int)
    for s,t,w,tolls in proof["claims"]:
        for a,k,v in tolls:
            sums[a,k] += v
    events = sorted(sums)
    values = [sums[z] for z in events]
    m = Options(table, [[pair] for pair in events], cap)
    excess = {}
    for e,states in m.by_chain.items():
        divisor = max((sum(values[r] for r in st.rows)+st.cost-1)//st.cost for st in states)
        if divisor>den and e not in skip:
            excess[e] = divisor
    claims = proof["claims"].copy()
    tasks,ids = [],[]
    for i,(s,t,w,tolls) in enumerate(claims):
        if not any(table.arcs[a][0] in excess for a,k,v in tolls):
            continue
        new = [(a,k,v*den//excess.get(table.arcs[a][0],den)) for a,k,v in tolls]
        tasks.append((s,t,0,[(a,k,v) for a,k,v in new if v]))
        ids.append(i)
    if tasks:
        answers = pool.weigh(tasks)
        require(len(tasks)==len(answers),"missing adjusted charges")
        for i,(s,t,_,tolls),(cost,*_) in zip(ids,tasks,answers):
            claims[i] = [s,t,cost,tolls]
    return {"den":den,"claims":[row for row in claims if row[2]]}


def verify(pool,table,cap,proof,goal):
    """Recheck the proof without the search procedure or a numerical solver."""
    try:
        if not (type(goal) is int and goal>=0):
            return False
        tasks = []
        for s,t,v,tolls in proof["claims"]:
            require(type(s) is int and type(t) is int and s!=t and
                    (not table.sites or s in table.sites and t in table.sites),
                    "bad pair")
            require(type(v) is int and v>0 and
                    len({(a,k) for a,k,_ in tolls})==len(tolls),"malformed claim")
            require(all(type(a) is type(k) is int and 0<=a<len(table.arcs)
                        and 1<=k<=len(table.chains[table.arcs[a][0]])
                        and type(w) is int and w>0 for a,k,w in tolls)
                    and sum(w for a,k,w in tolls)<10**15,"bad toll")
            tasks.append((s,t,0,tolls))
        if bound(table,cap,proof)<goal:
            return False
        quoted = pool.weigh(tasks)
        return len(quoted)==len(tasks) and all(v==answer[0] for (_,_,v,_),answer
                                             in zip(proof["claims"],quoted))
    except (ValueError,TypeError,KeyError,IndexError):
        return False


@dataclass
class Prices:
    value: float
    weights: dict
    active: dict
    fractional: int


class Program:
    """Restricted path LP. Integral chain choices suffice for an actual list."""
    def __init__(self,table,cap,book):
        import numpy as np
        from scipy.sparse import csc_matrix
        paths = []
        levels = defaultdict(set)
        occurred = set()
        for i in sorted(book):
            for p in book[i]:
                for a,k in p:
                    levels[i,a].add(k)
                    occurred.add((a,k))
                paths.append((i,p))
        events = sorted(occurred)
        m = Options(table, [[event] for event in events], cap)
        self.events = events
        self.offers = []
        costs = []
        rr,cc,vv = [],[],[]
        self.rows = []
        reverse = defaultdict(list)
        index = {}
        for i,a in sorted(levels):
            for k in sorted(levels[i,a]):
                row = index[i,a,k] = len(self.rows)
                self.rows.append((i,a,k))
                reverse[a,k].append(row)
        demands = sorted(book)
        places = {i:j+len(self.rows)+len(m.by_chain) for j,i in enumerate(demands)}
        self.eq = {i:j for j,i in enumerate(demands)}
        for i,p in paths:
            col = len(costs)
            costs.append(0)
            active = [index[i,a,k] for a,q in p for k in levels[i,a] if k<=q]
            rr.extend(active+[places[i]])
            cc.extend([col]*(1+len(active)))
            vv.extend([1]*(1+len(active)))
        self.paths = paths
        for r,(e,states) in enumerate(m.by_chain.items()):
            for st in states:
                col = len(costs)
                costs.append(st.cost)
                self.offers.append((e,st))
                hit = [j for h in st.rows for j in reverse[events[h]]]
                rr.extend(hit+[len(self.rows)+r])
                cc.extend([col]*(1+len(hit)))
                vv.extend([-1]*len(hit)+[1])
        n = self.sep = len(self.rows)+len(m.by_chain)
        self.matrix = csc_matrix((np.array(vv,dtype=float),(rr,cc)),
                                 shape=(n+len(book),len(costs)))
        self.rhs = np.ones(n+len(book))
        self.rhs[:len(self.rows)] = 0.
        self.cost = np.array(costs,dtype=float)

    def lp(self,*,interior=False):
        from scipy.optimize import linprog,OptimizeWarning
        import warnings
        n = self.sep
        # For interior prices drop the upper limit of one unit of mass per
        # chain. Only feasibility of the integer proof matters. In fact the
        # relaxation has the same optimum. With mass > 1 combine portions of
        # two states attaining the least forward and least reverse depths.
        # Charge their union at no greater cost. A threshold losing mass was
        # met by every state, so may lose the excess above 1. If a single
        # state attains both minima one can just discard that excess from it.
        # For each chain finitely many choices suffice, or take a least-mass
        # optimum to rule out any positive reduction.
        stop = len(self.rows) if interior else n
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", message="Unrecognized options detected: .*run_crossover.*",
                                    category=OptimizeWarning)
            sol = linprog(self.cost,A_ub=self.matrix[:stop],b_ub=self.rhs[:stop],
                          A_eq=self.matrix[n:],b_eq=self.rhs[n:],
                          method="highs-ipm" if interior else "highs-ds",
                          options={"run_crossover":"off"} if interior else {})
        if not sol.success and interior:
            return self.lp()
        require(sol.success,"linear relaxation failed")
        tolls = defaultdict(list)
        for (i,a,k),y in zip(self.rows,sol.ineqlin.marginals):
            weight = round(-y*DEN)
            if weight>0:
                tolls[i].append((a,k,weight))
        weights = {i:(round(DEN*sol.eqlin.marginals[self.eq[i]]),t)
                   for i,t in sorted(tolls.items())
                   if sol.eqlin.marginals[self.eq[i]]>1.e-8}
        active = defaultdict(list)
        for (i,p),x in zip(self.paths,sol.x):
            if x>1.e-7:
                active[i].append(p)
        frac = sum(1.e-7<x<1-1.e-7 for x in sol.x[len(self.paths):])
        return Prices(float(sol.fun),weights,dict(active),int(frac))

    def integer(self,*,limit=None):
        """Minimize the common list for this book. Validate globally afterward."""
        import numpy as np
        from scipy.optimize import LinearConstraint,milp
        lb = self.rhs.copy()
        lb[:self.sep] = -np.inf
        options = {"mip_rel_gap":0.}
        if limit is not None:
            options["time_limit"] = limit
        integers = np.ones(len(self.cost),dtype=int)
        integers[:len(self.paths)] = 0
        sol = milp(self.cost,integrality=integers,options=options,
                   constraints=LinearConstraint(self.matrix,lb,self.rhs))
        require(sol.x is not None,"no integer incumbent")
        chosen = sol.x[len(self.paths):]
        require(np.all(np.abs(chosen-np.round(chosen))<1.e-6),"fractional state")
        return sorted(report for (_,st),x in zip(self.offers,chosen) if x>.5
                      for report in st.reports)


@dataclass
class Result:
    book: dict
    lp: Prices
    best: int
    proof: dict


def complete(pool,table,cap,book,*,unit=500000,rounds=100,interior=True,
             save=None,verbose=False):
    """Use cheap optimistic extensions to produce sparse exact toll claims.

    Only offers of chains not currently priced by the linear program acquire
    any extra charge. The potential computation compresses each claim. The
    final integer penalty calculation pays for all duplicated claims across
    routes and across directions, including every optimistic addition.
    """
    book = reduce_book(book)
    proof = {"den":DEN,"claims":[]}
    best = 0
    start = monotonic()
    require(type(unit) is int and unit>=0 and rounds>=1,"invalid search limits")
    for step in range(rounds):
        master = Program(table,cap,book)
        dual = master.lp(interior=interior)
        tasks = [(*i,unit,tolls) for i,(p,tolls) in dual.weights.items()]
        locked = {table.arcs[a][0] for _,_,_,tolls in tasks for a,k,w in tolls}
        data = pool.extend(tasks,locked)
        require(len(tasks)==len(data),"missing sparse claims")
        claims = []
        add = {}
        for (s,t,_,old),(w,_,p,tolls) in zip(tasks,data):
            price = dual.weights[s,t][0]
            if w>0:
                claims.append([s,t,w,tolls])
            if w<price-max(10,len(old)):
                path = tuple(sorted(map(tuple,p)))
                if path not in book[s,t]:
                    add[s,t] = path
        new = {"den":DEN,"claims":claims}
        value = bound(table,cap,new)
        gross = sum(w for _,_,w,_ in claims)/DEN
        if (gross>max(best,value) and
                (not add or step%10==0 or step+1==rounds or gross>dual.value-.8)):
            adjusted = clip(pool,table,cap,new)
            stronger = bound(table,cap,adjusted)
            if stronger>value:
                value,new = stronger,adjusted
        if value>best:
            best,proof = value,new
        if verbose:
            print(step,len(master.paths),round(dual.value,6),len(tasks),len(add),
                  round(sum(w for s,t,w,_ in claims)/DEN,3),value,best,
                  round(monotonic()-start,2),flush=True)
        if add:
            book = {i: family+([add[i]] if i in add else []) for i,family in book.items()}
            book = reduce_book(book)
        result = Result(book,dual,best,proof)
        if save:
            save(step,result,new)
        if not add or best+1.e-4>=dual.value:
            return result
    return result


def pricing(pool,table,cap,book,*,biases=(100000,1000,0),rounds=200,
            save=None,verbose=False):
    """Generate violation witnesses by shortest toll subject to the length cap.

    In early discovery rounds charge every activated physical position a
    small bias to discourage long detours. A claim in the proof always uses
    the unbiased minimum. The program is rerun on a book extended by new
    non-dominated columns when a profitable violation has been found.
    """
    require(biases and biases[-1]==0 and rounds>0,"final exact pass required")
    book = reduce_book(book)
    best = 0
    proof = {"den":DEN,"claims":[]}
    start = monotonic()
    previous = {}
    bias_iter = iter(biases)
    bias = next(bias_iter)
    need_resolve = True
    for step in range(rounds):
        if need_resolve:
            master = Program(table,cap,book)
            dual = master.lp()
        tasks = []
        todo = {}
        for i,(price,tolls) in dual.weights.items():
            key = (i,bias,tuple(tolls))
            todo[i] = key
            if key not in previous:
                tasks.append((*i,bias,tolls))
        if tasks:
            prices = pool.weigh(tasks)
            require(len(prices)==len(tasks),"missing toll minima")
            for (s,t,_,_),answer in zip(tasks,prices):
                previous[todo[s,t]] = answer[:3]
        claims = []
        add = {}
        for i,key in todo.items():
            price,tolls = dual.weights[i]
            w,_,p = previous[key]
            if not bias and w>0:
                claims.append([*i,w,tolls])
            if w<price-max(3,len(tolls)):
                path = tuple(sorted(map(tuple,p)))
                require(charges(path,tolls)+bias*sum(k for a,k in path)==w,
                        "wrong priced witness")
                if path not in book[i]:
                    add[i] = path
        previous = {key:previous[key] for key in todo.values()}
        check = {"den":DEN,"claims":claims}
        value = bound(table,cap,check)
        if value>best:
            best,proof = value,check
        if verbose:
            print(step,bias,len(master.paths),len(master.rows),dual.fractional,
                  round(dual.value,5),len(todo),len(tasks),len(add),value,best,
                  round(monotonic()-start,2),flush=True)
        if save:
            save(step,bias,Result(book,dual,best,proof))
        if add:
            for i,path in add.items():
                book[i].append(path)
            book = reduce_book(book)
            need_resolve = True
        elif bias:
            bias = next(bias_iter)
            need_resolve = False
        else:
            return Result(book,dual,best,proof)
    raise RuntimeError("increase the pricing round limit")
