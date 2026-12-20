"""Optimize finite channel choices and certify exact lower bounds.

Floating point optimization is only a search aid. An accepted lower proof
uses pure-Python integer arithmetic. All state lists come from model.Options.
"""
from collections import defaultdict

from .model import require

DEN = 10**8


def _matrix(m,rows,unused):
    import numpy as np
    from scipy.sparse import csc_matrix
    pos={r:i for i,r in enumerate(sorted(rows))}
    columns=[]
    rr,cc,vs,costs=[],[],[],[]
    count=0
    for e in sorted(unused):
        used=False
        for st in m.by_chain[e]:
            active=[pos[i] for i in st.rows if i in pos]
            if not active:
                continue
            col=len(columns)
            columns.append((e,st))
            rr.extend(active+[len(rows)+count])
            cc.extend([col]*(1+len(active)))
            vs.extend([-1]*len(active)+[1])
            costs.append(st.cost)
            used=True
        count+=int(used)
    rhs=np.array([-1]*len(rows)+[1]*count,dtype=float)
    shape=len(rhs),len(columns)
    A=csc_matrix((np.array(vs,dtype=float),(rr,cc)),shape=shape)
    return columns,np.array(costs,dtype=float),A,rhs


def _check(m,selected):
    hit=set()
    reports=[]
    used=set()
    for e,st in selected:
        require(e not in used,"two states of a chain")
        used.add(e)
        hit.update(st.rows)
        reports.extend(st.reports)
    require(hit==set(range(m.n)),"uncovered clause")
    return sorted(reports)


def solve(m):
    """Return a candidate actual report list, later tested on every trip."""
    if not m.n:
        return []
    import numpy as np
    from scipy.optimize import LinearConstraint, milp
    rows,unused=set(range(m.n)),set(m.by_chain)
    cols,costs,A,b=_matrix(m,rows,unused)
    answer=milp(costs,integrality=1,constraints=LinearConstraint(A,ub=b),
                options={"mip_rel_gap":0})
    require(answer.success and answer.x is not None and
            np.all(np.abs(answer.x-np.round(answer.x))<1e-5),"no integer incumbent")
    return _check(m,[col for col,x in zip(cols,answer.x) if x>.5])


def packing(m,rows,unused,weights):
    """The integer ceiling of a lower bound with per-chain penalties.

    Weights use a common positive denominator DEN. A chosen state can pay
    the weights of its hit rows up to its own cost plus its chain's maximum
    positive shortfall. Charge that shortfall once for each available chain.
    """
    w={}
    for row,value in weights:
        require(type(row) is int and row in rows and row not in w and
                type(value) is int and value>0,"bad packing weight")
        w[row]=value
    bound=sum(w.values())
    for e in unused:
        worst=max(sum(w.get(r,0) for r in st.rows)-DEN*st.cost
                  for st in m.by_chain[e])
        bound-=max(0,worst)
    return (bound+DEN-1)//DEN


def _absent(m,rows,unused):
    live=set()
    for e in unused:
        for st in m.by_chain[e]:
            live.update(st.rows)
    return min(rows-live,default=None)


def certify(m,target):
    """Exhibit a lower proof matching an integer cover, or raise an error."""
    from scipy.optimize import linprog

    def descend(rows,unused,goal):
        if goal<=0:
            return ["pack",[]]
        missing=_absent(m,rows,unused)
        if missing is not None:
            return ["missing",missing]
        require(rows,"bound exceeds a feasible cover")
        cols,c,A,b=_matrix(m,rows,unused)
        lp=linprog(c,A_ub=A,b_ub=b,method="highs")
        require(lp.success,"unexpected infeasible relaxation")
        weights=[[r,round(-DEN*y)] for r,y in zip(sorted(rows),lp.ineqlin.marginals)
                 if round(-DEN*y)>0]
        if packing(m,rows,unused,weights)>=goal:
            return ["pack",weights]
        choices=defaultdict(float)
        for (e,st),x in zip(cols,lp.x):
            if 1e-7<x<1-1e-7:
                choices[e]+=min(x,1-x)*len(set(st.rows) & rows)
        require(choices,"an integral relaxation cannot certify the requested bound")
        e=max(choices,key=lambda a:(choices[a]/len(m.by_chain[a]),-a))
        later=unused-{e}
        kids=[descend(rows,later,goal)]
        for st in m.by_chain[e]:
            kids.append(descend(rows.difference(st.rows),later,goal-st.cost))
        return ["chain",e,kids]
    tree=descend(set(range(m.n)),set(m.by_chain),target)
    require(verify(m,target,tree),"internal error in bound proof")
    return tree


def verify(m,target,tree):
    """Validate every branch and exact packing. No numerical solver required."""
    def visit(rows,unused,goal,node):
        require(type(node) is list and node,"empty proof")
        if node[0]=="pack":
            return (len(node)==2 and type(node[1]) is list and
                    packing(m,rows,unused,node[1])>=goal)
        if node[0]=="missing":
            return (len(node)==2 and type(node[1]) is int and node[1] in rows and
                    _absent(m,{node[1]},unused)==node[1])
        require(len(node)==3 and node[0]=="chain","unexpected branch type")
        _,e,kids=node
        require(type(e) is int and e in unused and type(kids) is list and
                len(kids)==len(m.by_chain[e])+1,"incomplete branch")
        later=unused-{e}
        if not visit(rows,later,goal,kids[0]):
            return False
        return all(visit(rows.difference(st.rows),later,goal-st.cost,kid)
                   for st,kid in zip(m.by_chain[e],kids[1:]))
    try:
        return (type(target) is int and target>=0 and
                visit(set(range(m.n)),set(m.by_chain),target,tree))
    except (ValueError,TypeError,IndexError,KeyError,RecursionError):
        return False
