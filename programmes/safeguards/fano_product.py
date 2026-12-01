"""Verify the 147-edge Fano product and construct colorings below its threshold."""
from collections import defaultdict, deque
from itertools import combinations, product
from random import Random

LINES = [sum(1 << ((i+j) % 7) for j in (0,1,3)) for i in range(7)]


def weighted_count(edges, choices):
    # 49 times the conditional expected number of retained graph edges.
    total=0
    for i,a,j,b in edges:
        if any(block in choices and choices[block]!=line for block,line in ((i,a),(j,b))):
            continue
        total += 7**(int(i in choices)+int(j in choices))
    return total


def color_sparse(n, edges):
    if len(edges)>=147:
        raise ValueError('this guarantee needs fewer than 147 distinct edges')
    choices={}
    for i in range(n):
        choices[i]=min(range(7),key=lambda a: weighted_count(edges, choices | {i:a}))
    graph=defaultdict(list)
    for i,a,j,b in edges:
        if a==choices[i] and b==choices[j]:
            graph[i].append(j)
            graph[j].append(i)
    assert sum(map(len,graph.values()))<=4
    side={}
    for root in range(n):
        if root in side:
            continue
        side[root]=0
        todo=deque([root])
        while todo:
            i=todo.popleft()
            for j in graph[i]:
                if j not in side:
                    side[j]=1-side[i]
                    todo.append(j)
                assert side[j]!=side[i]
    red=[LINES[choices[i]] ^ (127 if side[i] else 0) for i in range(n)]
    for i,a,j,b in edges:
        x,y=LINES[a]&red[i],LINES[b]&red[j]
        assert not (x==0 and y==0) and not (x==LINES[a] and y==LINES[b])
    return red


def small_extremizers():
    """Enumerate all triangle-covering families of size <=12 on four 2-choice blocks."""
    blocks=range(4)
    ids={edge:i for i,edge in enumerate((i,a,j,b) for i,j in combinations(blocks,2)
                                        for a,b in product(range(2),repeat=2))}
    requirements=[]
    for selected in product(range(2),repeat=4):
        triangles=[]
        for tri in combinations(blocks,3):
            triangles.append(sum(1<<ids[i,selected[i],j,selected[j]]
                                 for i,j in combinations(tri,2)))
        requirements.append(triangles)
    # On four vertices every nonbipartite graph contains a triangle.
    states={0}
    for options in requirements:
        states={mask|triangle for mask in states for triangle in options
                if (mask|triangle).bit_count()<=12}
    canonical={sum(1<<idx for (i,a,j,b),idx in ids.items() if i in tri and j in tri)
               for tri in combinations(blocks,3)}
    assert states==canonical
    return len(states)


def main():
    signatures=[]
    for assignment in range(128):
        red=any(assignment & line == line for line in LINES)
        blue=any(assignment & line == 0 for line in LINES)
        assert red != blue
        signatures.append((red,blue))
    for line in LINES:
        assert [other for other in LINES if (other&line) in (0,other)]==[line]
    triples=0
    for sigs in product(signatures,repeat=3):
        assert any((r and s) or (b and t) for (r,b),(s,t) in combinations(sigs,2))
        triples+=1
    def all_edges(n):
        return [(i,a,j,b) for i,j in combinations(range(n),2)
                for a,b in product(range(7),repeat=2)]
    full=all_edges(3)
    for i in range(len(full)):
        color_sparse(3,full[:i]+full[i+1:])
    rng=Random(901)
    for n in range(4,11):
        pool=all_edges(n)
        for count in [0,48,98,145,146]:
            color_sparse(n,rng.sample(pool,count))
    return dict(blocks_colorings=128,full_three_block_colorings=triples,
                single_deletions=len(full),irregular_examples=35,small_extremizers=small_extremizers())


if __name__=='__main__':
    import json
    print(json.dumps(main(),indent=2))
