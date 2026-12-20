"""Extend a restricted purchase to the full panel, then verify all trips."""
from collections import defaultdict

from .baseline import summary
from .columns import Program, reduce_book
from .model import require


def ordered_pairs(sites):
    return sorted((s,t) for s in sites for t in sites if s!=t)


def panel(pool,table,cap,plan,*,partial=False):
    pairs = ordered_pairs(table.sites)
    values = pool.run("F",pairs,table.ids(plan,cap))
    trips = [[s,t,*answer] for (s,t),answer in zip(pairs,values)]
    stats = summary(trips,table.sites)
    require(partial or not stats["infeasible"],"incomplete purchase")
    return {"reports":sorted(plan),"trips":trips}


def catalogue(pool,paths,active):
    choices = [(s,t,p) for s,t,p in paths if (s,t) in active]
    items = pool.events(choices)
    require(len(items)==len(choices),"incomplete path transcription")
    book = defaultdict(list)
    for (s,t,_),events in zip(choices,items):
        book[s,t].append(events)
    require(set(book)==active,"incomplete path catalogue")
    return reduce_book(book)


def _covered(table,paid,events):
    for a,k in events:
        e,rev = table.arcs[a]
        ids = table.chains[e]
        require(1<=k<=len(ids),"invalid position")
        if any(r not in paid for r in (ids[:k] if rev else ids[-k:])):
            return False
    return True


def separate(pool,table,cap,plan,book):
    """Learn feasible missing routes. Return the still infeasible demands.

    This is a discovery shortcut. The final panel must be checked with
    panel(), which ignores the supplied book of activation vectors.
    """
    paid = table.ids(plan,cap)
    missing = [i for i,family in sorted(book.items())
               if not any(_covered(table,paid,p) for p in family)]
    options = pool.run("F",missing,paid)
    require(len(missing)==len(options),"missing feasibility checks")
    unserved = []
    paths = []
    for i,(d,w,p) in zip(missing,options):
        if w<0:
            unserved.append(i)
        else:
            paths.append((*i,p))
    for i,family in catalogue(pool,paths,{(s,t) for s,t,_ in paths}).items():
        require(all(_covered(table,paid,p) for p in family),"incorrect witness")
        book[i].extend(family)
    return unserved


def recover(pool,table,cap,book,selected,*,limit=None,verbose=False):
    """Try a smaller set of constraints and expand it on actual failures.

    Each failure introduces a new demand. A plan serving this entire book
    may still require a larger purchase than the model optimum. Only a
    separate whole-panel lower proof can certify optimality.
    """
    active = set(selected)
    require(active and active<=set(book),"invalid initial constraints")
    while True:
        model = Program(table,cap,{i:book[i] for i in active})
        plan = model.integer(limit=limit)
        failed = set(separate(pool,table,cap,plan,book))
        if verbose:
            print("recover",len(active),len(plan),len(failed),flush=True)
        if not failed:
            return plan,active
        require(failed.isdisjoint(active),"selected path not covered")
        active.update(failed)
