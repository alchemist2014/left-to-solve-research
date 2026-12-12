"""Final triple (-3,1,9), even k. Bound the number of starts of 14-progressions."""
from collections import deque
from itertools import product

# At column t update both sides at the same index. Validate A at t-3 and
# B at t-9. A mark i has neighbors B(i+3,i,i-1,i-9), in ascending label
# order. Keep 14 A bits for the payoff and 12 B bits for the delayed tests.
def bit(x,j):
    return (x>>j)&1

def extend(state, time=None):
    x,y,used=state
    for a,b in product((0,1),repeat=2):
        if time==0 and (not a or not b):
            continue
        if time==3 and not b:
            continue
        X,Y=2*x+a,2*y+b
        seen=used
        for side,center,partner,ages in [(0,bit(X,3),Y,(0,3,4,12)),
                                          (1,bit(Y,9),X,(12,9,8,0))]:
            rows=tuple(j for j,h in enumerate(ages) if bit(partner,h))
            if not center:
                if len(rows)>1:
                    break
            elif len(rows)==3:
                if side==0 and time==3:
                    break
            else:
                if rows not in ((0,1),(1,2),(1,3)):
                    break
                if side==0 and ((rows==(0,1)) != (time==3)):
                    break
                event=1 << (3*side+rows[1]-1)
                if seen & event:
                    break
                seen |= event
        else:
            cost=a*(1-bit(X,14))
            yield (X%16384,Y%4096,seen),cost

def solve():
    # Evaluate the first four columns with a forced initial low-only mark.
    src={(0,0,0):0}
    for t in range(4):
        src={n:p+w for s,p in src.items() for n,w in extend(s,t)}
    graph={}
    q=deque(src)
    finish=set()
    while q:
        s=q.popleft()
        if s in graph:
            continue
        graph[s]=[]
        x,y,f=s
        if x%4096==0 and y==0:
            if bit(x,12) and f==63:
                finish.add(s)
            continue
        for n,cost in extend(s):
            graph[s].append((n,cost))
            q.append(n)
    # Reverse value iteration. An extra pass with no change is the proof
    # that no walk to a terminal can exceed the computed potential.
    bound={z:0 for z in finish}
    for step in range(len(graph)+1):
        changed=False
        for u,arcs in graph.items():
            for v,cost in arcs:
                if v in bound and bound.get(u,-1)<bound[v]+cost:
                    bound[u]=bound[v]+cost
                    changed=True
        if not changed:
            break
    assert not changed
    assert all(u in bound and bound[u]>=bound[v]+c
               for u,arcs in graph.items() for v,c in arcs if v in bound)
    top=max(p+bound[s] for s,p in src.items() if s in bound)
    print('states',len(graph),'arcs',sum(map(len,graph.values())),
          'terminals',len(finish),'viable',len(bound),'maximum',top)
    assert top<=7
    # The costs of the first four columns equal their A counts. On each
    # later transition the least significant new A bit contributes to |A|.
    seen={(s,p%7) for s,p in src.items() if s in bound}
    work=deque(seen)
    while work:
        u,residue=work.popleft()
        for v,_ in graph[u]:
            if v not in bound:
                continue
            item=(v,(residue+bit(v[0],0))%7)
            if item not in seen:
                seen.add(item)
                work.append(item)
    residues={n for v,n in seen if v in finish}
    print('attainable terminal sizes modulo 7',sorted(residues))
    assert residues=={0}
if __name__=='__main__':
    solve()
