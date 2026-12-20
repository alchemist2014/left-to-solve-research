"""Check a 16-vertex two-level conflict with exact full-observation DP."""
from itertools import product
from fractions import Fraction
import json

if __package__:
    from .verify_physical import solve
else:
    from verify_physical import solve


def graph(costs, weights, short=1):
    source, target = "s", ""
    edges = {}
    for depth in range(1, 4):
        for word in product("01", repeat=depth):
            v = "".join(word)
            edges[v] = v, v[:-1], short
            if depth == 3:
                edges["arm", v] = source, v, costs[int(v[1:], 2)]
    worlds = {}
    def insert(frontier, chosen):
        for winner, weight in zip(frontier, chosen, strict=True):
            if weight:
                closed = frozenset(set(frontier) - {winner})
                assert closed not in worlds
                worlds[closed] = weight
    a,b,c,d,e,f,g = weights
    for i, j in (("0","1"), ("1","0")):
        insert([i+"00",i+"01",i+"1",j], [a,b,c,a])
        insert([i+"0",i+"10",i+"11",j], [0,d,e,0])
    insert(["00","01","10","11"], [f,g,f,g])
    return source, target, edges, worlds


def run(costs, weights, short=1):
    network = graph(costs, weights, short)
    online, informed, states = solve(*network)
    quotient = Fraction(online, informed)
    return dict(online=online, informed=informed, states=states,
                quotient=str(quotient), decimal=float(quotient))


if __name__ == "__main__":
    data = run([1000000,1022540,1061479,1146455],
               [77819,79688,82603,287,9922,76886,81613])
    assert Fraction(data['quotient']) > Fraction(401,100)
    print(json.dumps(data, indent=2))

