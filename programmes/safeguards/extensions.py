"""Exhaustive finite checks for the staffing and graph-template results."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json


def matchings(points):
    if not points:
        yield ()
        return
    first, *rest = points
    for j, other in enumerate(rest):
        for remaining in matchings(rest[:j] + rest[j+1:]):
            yield ((first, other),) + remaining


def blocked(rule, votes):
    return all((a in votes) == (b in votes) for a, b in rule)


def staffing():
    people = tuple("ABCDEFGH")
    cuts = [set(group) for group in combinations(people, 4) if "A" in group]
    rows = [list(map(tuple, line.split())) for line in
            Path(__file__).with_name("eight-office-rules.txt").read_text().splitlines()]
    assert len(rows)==13 and set(''.join(a+b for row in rows for a,b in row))==set(people)
    assert all(len(row)==3 and len(set(''.join(a+b for a,b in row)))==6 for row in rows)
    essential = set()
    for k in range(9):
        for assignment in combinations(people, k):
            failures = [i for i,row in enumerate(rows) if blocked(row, assignment)]
            assert failures
            if len(failures)==1:
                essential.add(failures[0])
    assert len(essential)==13
    count=0
    for group in combinations(people, 6):
        for rule in matchings(group):
            clause_cuts = [s for s in cuts if blocked(rule, s)]
            assert len(clause_cuts)==3
            for a,b in combinations(people, 2):
                assert sum((a in s)==(b in s) for s in clause_cuts) in (1,3)
            count+=1
    balanced={}
    for n in (9,10):
        cuts_n=[s for s in combinations(range(n), n//2) if n%2 or 0 in s]
        balanced[n]=[len(cuts_n),sum(blocked(((0,1),(2,3),(4,5)),s) for s in cuts_n)]
        assert balanced[n]==[126,12]
    return dict(assignments=256, rules_tested=count, essential_rules=len(essential), balanced=balanced)


def cyclic_nine():
    def translate(rule):
        return tuple(sorted(tuple(sorted(((a+1)%9,(b+1)%9))) for a,b in rule))
    def orbit(rule):
        members={rule}
        other=translate(rule)
        while other not in members:
            members.add(other)
            other=translate(other)
        return members
    rules={r for group in combinations(range(9),6) for r in matchings(group)}
    groups=[]
    while rules:
        members=orbit(min(rules))
        rules-=members
        groups.append(members)
    # Enumerate both sides' labels, including complements and constant assignments.
    assignments=[set(i for i in range(9) if mask>>i&1) for mask in range(512)]
    def blocked_mask(family):
        return sum(1<<j for j,votes in enumerate(assignments)
                   if any(blocked(rule,votes) for rule in family))
    covered=[blocked_mask(group) for group in groups]
    all_votes=(1<<512)-1
    by_size=Counter()
    def inspect(start,size,union):
        by_size[size]+=1
        assert union!=all_votes
        for j in range(start,len(groups)):
            next_size=size+len(groups[j])
            if next_size<=12:
                inspect(j+1,next_size,union|covered[j])
    inspect(0,0,0)
    assert set(map(len,groups))=={3,9}
    seeds=[((0, 1), (3, 4), (6, 7)), ((0, 2), (3, 6), (5, 8)), ((0, 4), (1, 6), (3, 7))]
    witness=set().union(*(orbit(seed) for seed in seeds))
    assert len(witness)==15 and blocked_mask(witness)==all_votes
    return dict(orbit_sizes=dict(Counter(map(len,groups))),
                families_tested=dict(sorted(by_size.items())),witness_seeds=seeds)


def cycles(edges,n):
    graph=set(edges)
    for k in range(3,n+1,2):
        for subset in combinations(range(n),k):
            for order in permutations(subset[1:]):
                if order[0]>order[-1]:
                    continue
                path=(subset[0],)+order
                cycle={tuple(sorted((path[i-1],path[i]))) for i in range(k)}
                if cycle<=graph:
                    yield cycle


def weighted_template(counts,edges):
    # Enumerate every family directly with every selector and every block coloring.
    n=len(counts)
    unions=[(i,a,j,b) for i,j in edges for a in range(counts[i]) for b in range(counts[j])]
    necessary=set()
    for choice in product(*(range(h) for h in counts)):
        for colors in product(range(2),repeat=n-1):
            c=(0,)+colors
            mask=sum(1<<k for k,(i,a,j,b) in enumerate(unions)
                     if choice[i]==a and choice[j]==b and c[i]==c[j])
            necessary.add(mask)
    cycle_masks=[sum(1<<k for k,(i,a,j,b) in enumerate(unions) if (i,j) in cycle)
                 for cycle in cycles(edges,n)]
    best=min((m.bit_count() for m in cycle_masks),default=None)
    predictions={m for m in cycle_masks if m.bit_count()==best}
    actual=set()
    for m in range(1<<len(unions)):
        if all(m & condition for condition in necessary):
            if best is None or m.bit_count()<=best:
                actual.add(m)
    assert actual==predictions
    return dict(families_checked=1<<len(unions),minimum=best,extremizers=len(actual))


if __name__=="__main__":
    square=[(0,1),(1,2),(2,3),(0,3)]
    pentagon=[(0,1),(1,2),(2,3),(3,4),(0,4)]
    examples=[([1,2,1,2],square),([1,2,1,2,1],pentagon),
              ([2,1,2,1],square+[(0,2)]),([1,2,1,1,2],pentagon+[(0,2),(1,3)])]
    print(json.dumps(dict(staffing=staffing(),cyclic_nine=cyclic_nine(),templates=[weighted_template(*x) for x in examples]),indent=2))
