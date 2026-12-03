"""Independent physical box tests on every type composition in dimension up to six."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json


def occupied(x,y,z):
    t=(x,y,z)
    if 0 in t:
        return False
    blue=t.count(2)
    return (blue==1) or (blue==0 and t.count(3)%2==1)


def compare(n):
    sides=[side for side in combinations_with_replacement(range(4),n) if len(set(side)-{0})>=2]
    pair_lists={side:list(set(combinations(side,2))) for side in sides}
    hist=Counter()
    number=0
    for sa,sb,sc in combinations_with_replacement(sides,3):
        number+=1
        # Directly check all pairs of X and Y positions, counting physical common Z positions.
        if any(sum(occupied(a,b,c) and occupied(aa,b,c) and occupied(a,bb,c)
                        and occupied(aa,bb,c) for c in sc)>=2
               for a,aa in pair_lists[sa] for b,bb in pair_lists[sb]):
            continue
        edge_count=sum(occupied(a,b,c) for a,b,c in product(sa,sb,sc))
        hist[edge_count]+=1
    maximum=max(hist)
    assert maximum==({2:6,3:18}.get(n,3*n*n-4*n+2))
    return {"states_up_to_type_and_side_order":number,"admissible":sum(hist.values()),
            "maximum":maximum,"maximizing_states":hist[maximum]}


if __name__=='__main__':
    print(json.dumps({n:compare(n) for n in range(2,7)},indent=2))
