"""Find a two-leaf proof where an unconditioned fractional bound falls short."""
from itertools import product

from .columns import DEN,Program,penalty,clip,reduce_book
from .model import require


def _pivot(table,a,k):
    require(type(a) is int and 0<=a<len(table.arcs),"bad branch arc")
    pivot,side = table.arcs[a]
    require(type(k) is int and 1<=k<=len(table.chains[pivot]),"bad branch depth")
    return pivot,side


def conditioned(table,cap,proof,a,k,take):
    """Scaled signed bound when the suffix on a is covered (or falls short).

    A partially covered chain has a gap, and no interval of its reports
    bridges that gap. Full coverage is priced as a separate option.
    """
    den = proof["den"]
    pivot,side = _pivot(table,a,k)
    n = len(table.chains[pivot])
    require(type(take) is bool,"bad branch")
    options = [{0,n},{0,n}]
    options[side].add(k)
    relevant,rest = [],[]
    for s,t,w,tolls in proof["claims"]:
        for b,q,v in tolls:
            e,direction = table.arcs[b]
            if e==pivot:
                relevant.append((direction,q,v))
                options[direction].add(q)
            else:
                rest.append((b,q,v))
    worst = None
    for f,r in product(*options):
        if ((f,r)[side]>=k)!=take:
            continue
        if f+r>=n and (f!=n or r!=n):
            continue
        revenue = sum(v for h,q,v in relevant if (f,r)[h]>=q)
        cost = len(table.cover(pivot,range(n-f,n),cap))
        if f<n:
            cost += len(table.cover(pivot,range(r),cap))
        excess = revenue-den*cost
        if worst is None or excess>worst:
            worst = excess
    require(worst is not None,"empty split")
    return sum(w for s,t,w,_ in proof["claims"])-worst-penalty(table,cap,den,rest)


def branch(pool,table,cap,book,a,k,goal,*,unit=500000,rounds=25,verbose=False):
    """Encourage different optimal faces with a small price change.

    This is heuristic discovery. At each leaf only original prices count.
    The independent verifier ignores the LP, the catalogue and the change.
    """
    pivot,_ = _pivot(table,a,k)
    book = reduce_book(book)
    tree = ["split",a,k]
    for take in (False,True):
        for step in range(rounds):
            master = Program(table,cap,book)
            for j,(e,state) in enumerate(master.offers,len(master.paths)):
                if e!=pivot:
                    continue
                if any(b==a and q>=k for b,q in (master.events[r] for r in state.rows)):
                    master.cost[j] += -.95 if take else 1.
            dual = master.lp(interior=True)
            tasks = [(*i,unit,tolls) for i,(v,tolls) in dual.weights.items()]
            locked = {table.arcs[b][0] for _,_,_,tolls in tasks for b,q,v in tolls}
            quotes = pool.extend(tasks,locked|{pivot})
            require(len(quotes)==len(tasks),"incomplete quote table")
            claims = []
            add = {}
            for (s,t,u,old),(w,_,p,tolls) in zip(tasks,quotes):
                if w:
                    claims.append([s,t,w,tolls])
                price = dual.weights[s,t][0]
                if w<price-max(10,len(old)):
                    path = tuple(sorted(map(tuple,p)))
                    if path not in book[s,t]:
                        add[s,t] = path
            proof = {"den":DEN,"claims":claims}
            value = conditioned(table,cap,proof,a,k,take)
            if value<=(goal-1)*DEN:
                adjusted = clip(pool,table,cap,proof,skip={pivot})
                improved = conditioned(table,cap,adjusted,a,k,take)
                if improved>value:
                    proof,value = adjusted,improved
            if verbose:
                print("branch",take,step,round(dual.value,6),len(tasks),
                      len(add),value,flush=True)
            if value>(goal-1)*DEN:
                tree.append(proof)
                break
            require(add,"no useful column, try another split")
            for i,path in add.items():
                book[i].append(path)
            book = reduce_book(book)
        else:
            raise ValueError("try more rounds or a different split")
    return tree
