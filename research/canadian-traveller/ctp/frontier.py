"""Nondominated (individual checks, clear distance) choices for one closure."""
from heapq import heappop, heappush
from math import inf


def choices(p,g=2,*,extra=20):
    """Use a fast_deadline.Problem. Return one plan per change in length.

    Include all efficient points up through the minimum plus extra checks.
    extra=None returns the entire frontier. g=None removes the distance cap.
    Both objectives are exact. A paid check can later prove unnecessary
    when an earlier check already finds the sole blockage.
    """
    p._validate(g)
    if extra is not None and (type(extra) is not int or extra<0):
        raise ValueError("expected a nonnegative integer or None")
    index,s = p.index,p.s
    p.settled = 0
    p.searches += 1
    # A shortest clear path dominates every more expensive plan. For now
    # charge even the globally mandatory links so index.minimum is valid.
    limit = len(p.evaluate(p.base,g).queries)+p.mandatory
    end = inf if g is None else (g.numerator*p.D)//g.denominator-p.D+1
    queue = [(index.minimum[s],0,s,-1,-1)]
    known,records,answers = [inf]*len(index.d),[],[]
    while queue:
        price,z,u,parent,last = heappop(queue)
        if price>limit:
            break
        if z>=end or z>=known[u]:
            continue
        known[u] = z
        p.settled += 1
        if u==p.t:
            steps = []
            while parent!=-1:
                steps.append(last)
                parent,last = records[parent]
            witness = p.evaluate(reversed(steps),g)
            if (len(witness.queries)+p.mandatory,witness.length-p.D)!=(price,z):
                raise AssertionError("inconsistent price or length")
            if not answers and extra is not None:
                limit = min(limit,price+extra)
            answers.append(witness)
            if not z or price==limit:
                break
            # A later target must strictly improve this excess.
            end = z
            continue
        spent = price-index.minimum[u]
        # Every improving suffix has excess < end-z and artificial cost
        # <= limit-spent. Static weighted shortest paths can rule this out.
        if any(z+values[u]-k*(limit-spent)>=end
               for k,(values,_) in index.guides.items()):
            continue
        rec = len(records)
        records.append((parent,last))
        for v,reduced,e in index.out[u]:
            new = z+reduced
            if new<end and new<known[v]:
                lower = spent+p._count(u,e,z,g)+index.minimum[v]
                if lower<=limit:
                    heappush(queue,(lower,new,v,rec,e))
    if not answers:
        raise AssertionError("even the baseline must be feasible")
    return tuple(answers)
