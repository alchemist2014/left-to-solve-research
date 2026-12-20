"""Exact finite checks for the many-tier lower bound.

No third-party dependencies. The small tests compare a direct posterior
enumeration for the relaxed game to the separate integer-polynomial formula.
The large examples use conservative finite rational error bounds.
"""
from fractions import Fraction as Q
from functools import cache
import json


tau = Q(13, 25)
Y = tau**3 / (3-Q(3,2)*tau*tau)
ideal = Y - tau**4/2 - 2*Y*tau**3/3


def f(t):
    return t*(t+Y)


def integral(t):
    return t**3/3 + Y*t*t/2


def data(m,b):
    assert b >= m+1
    points = [tau*j/m for j in reversed(range(m+1))]
    y = [integral(x)-integral(z) for x,z in zip(points, points[1:])]
    c = [Q(0)]
    for x,w in zip(points,y):
        c.append(c[-1]+2*w/f(x))
    slots = [[0] + [j]*(b-1-(m-j)) + list(range(j+1,m+1))
             for j in range(1,m+1)]
    assert all(len(row) == b for row in slots)
    return points,y,c,slots


def precheck(m,b,n):
    points,y,c,slots = data(m,b)
    nu = Q(1,m)
    d = [1+coeff/n for coeff in c]
    u = sum(y[i]*sum(c[s] for s in row)/(b-1) for i,row in enumerate(slots))
    z = nu*sum(c[s] for row in slots for s in row)
    qintegral = sum((c[i+1]-c[i])*integral(t)-2*t*y[i]
                    for i,t in enumerate(points[:-1]))
    assert c[-1] <= 2*tau
    assert qintegral == sum((c[i+1]-2*t)*y[i] for i,t in enumerate(points[:-1]))
    assert Y-u+qintegral >= ideal-2*Y*tau/m-2*tau*Y*m/(b-1)
    informed = n*n*(1+Y) + n*(b-1+u) + z
    finite = n*n*(Y-u+qintegral) - n*(2*Y+(b-1)*u+z) - (b-1)*z
    return y,c,slots,d,informed,finite


def direct(m,b,n):
    """Enumerate winners after every possible known set of failed trunks.

    Each world has a distinguished group and a shape. One slot in that shape
    or one other entire group is live. Only the first nontrunk failure unveils
    the whole partition. All later choices and all returns cost one each.
    """
    y,c,slots,d,informed,finite = precheck(m,b,n)
    nu = Q(1,m)
    possible = {}
    actions = [(0,0)] + [(tier,j) for tier in range(1,m+1)
                         for j in range(b-1-(m-tier))]
    def selected(leaf,i):
        tier,idx = leaf
        if tier < i+1:
            return 0
        if tier == i+1:
            return 1+idx
        return slots[i].index(tier)
    for active in range(n):
        for i,row in enumerate(slots):
            for f in range(b):
                w = nu if f == 0 else nu+n*y[i]/(b-1)
                possible[active,i,active,f] = w
            for other in range(n):
                if active != other:
                    possible[active,i,other,0] = nu
    assert sum(w*d[slots[shape][slot]]
               for (_,shape,_,slot),w in possible.items()) == informed
    @cache
    def value(trunks):
        remaining = set(range(n))-trunks
        scores = []
        for group in remaining:
            for leaf in actions:
                cost = 0
                revealed = {}
                for (active,shape,winner,slot),w in possible.items():
                    if active in trunks or winner in trunks:
                        continue
                    cost += w*d[leaf[0]]
                    if active == group:
                        f = selected(leaf,shape)
                        if winner == active and f == slot:
                            continue
                        cost += w
                        revealed.setdefault(shape,[]).append(w)
                    elif winner != group:
                        cost += w
                # A trunk failure leaves just a smaller prior.
                if len(remaining)>1:
                    cost += value(trunks|{group})
                for branch in revealed.values():
                    cost += sum((2*j+1)*w for j,w in enumerate(
                                sorted(branch, reverse=True)))
                scores.append(cost)
        return min(scores)
    got = value(frozenset())
    formula = 0
    for q in range(n):
        formula += min(d[l]*(q+1)*(b+n*Y+q)+q*(b+n*Y+q-1)+
                       (q+b-1)*(q+b)+n*(b*Y-2*sum(y[:l]))
                       for l in range(m+1))
    assert got == formula
    assert got-(n+b-1)*informed >= finite
    return len(possible)


def coarse(m,b,n):
    # Each increment c_i-c_(i-1) <= 2*(t_i-t_(i+1)).
    # Mesh loss is at most 2*Y*tau/m. Shape loss at most 2*tau*Y*m/(b-1).
    u,z = 2*tau*Y, 2*tau*(b-1)
    d = n*n*(1+Y)+n*(b-1+u)+z
    a = ideal-2*Y*tau/m-2*tau*Y*m/(b-1)
    g = n*n*a-n*(2*Y+(b-1)*u+z)-(b-1)*z
    return g/d


def main():
    assert integral(tau) == Y == Q(4394,81075)
    assert ideal/(1+Y) == Q(95453059,8012718750) > Q(1,84)
    trials = [direct(m,b,n) for m in range(1,4)
              for b in range(m+1,m+4) for n in range(1,5)]
    examples = []
    for m,b,n in [(100,10**5,10**10),(20000,10**9,10**17)]:
        gap = coarse(m,b,n)
        examples.append({"m":m,"b":b,"n":n,"bound":str(gap),"decimal":float(gap)})
    assert Q(examples[0]["bound"])>Q(1,100)
    assert Q(examples[1]["bound"])>Q(1,84)
    print(json.dumps({"small_games":len(trials),"worlds":sum(trials),
                      "liminf":str(ideal/(1+Y)),"examples":examples},indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()

