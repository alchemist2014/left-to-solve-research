"""Complete reachable minimal binary DFAs on the suffix after the leading one."""

from collections import Counter, deque
from itertools import product
import json


def graphs(k):
    """Breadth-first state numbering: unnamed states are introduced in order."""
    for destinations in product(range(k), repeat=2*k):
        high = 0
        for i, dest in enumerate(destinations):
            if i//2 > high or dest > high+1:
                break
            high = max(high, dest)
        else:
            if high == k-1:
                yield tuple(zip(destinations[::2], destinations[1::2]))


def minimal(graph, final):
    partition = tuple((final >> i) & 1 for i in range(len(graph)))
    while True:
        ids = {}
        nxt = tuple(ids.setdefault((partition[i], partition[a], partition[b]),
                                   len(ids)) for i,(a,b) in enumerate(graph))
        if len(set(partition)) == len(ids):
            return len(ids) == len(graph)
        partition = nxt


def degree(graph, final):
    k = len(graph)
    reach = [{i, *graph[i]} for i in range(k)]
    for v in range(k):
        for i in range(k):
            if v in reach[i]:
                reach[i].update(reach[v])
    productive = {i for i in range(k) if any(final & (1<<j) for j in reach[i])}
    components = {tuple(j for j in sorted(productive) if j in reach[i] and i in reach[j])
                  for i in productive}
    cyclic = []
    for comp in components:
        if len(comp)==1 and comp[0] not in graph[comp[0]]:
            continue
        if any(sum(j in comp for j in graph[i]) != 1 for i in comp):
            return -1
        cyclic.append(comp[0])
    # Reachability totally orders the SCCs on any one productive path.
    best = 0
    for mask in range(1<<len(cyclic)):
        chosen = [v for j,v in enumerate(cyclic) if mask>>j & 1]
        if all(x in reach[y] or y in reach[x] for x in chosen for y in chosen):
            best = max(best,len(chosen))
    return best


def prefix_failure(graph, final, zero, cutoff=8191):
    states = [0,0]
    marks = [0] if zero else []
    counts = {}
    for b in range(1,cutoff+1):
        if b>1:
            states.append(graph[states[b//2]][b%2])
        if final & (1<<states[b]):
            marks.append(b)
            for a in marks:
                total = a+b
                if counts.get(total,0)==3:
                    return total
                counts[total]=counts.get(total,0)+1
    return None



class PairCounter:
    """MSB-first digit addition. Counts each a<=b once, saturation at four."""
    def __init__(self, graph, final, zero):
        k = len(graph)
        # State k pads leading zeros. The first real digit 1 starts suffix DFA.
        states = list(graph)+[(k,0)]
        self.initial = (((k,k,0,False),1),)
        self.accept = set()
        self.transitions = [{},{}]
        for qa,qb,c,less in product(range(k+1),range(k+1),range(2),[False,True]):
            state=(qa,qb,c,less)
            def accepting(x):
                return zero if x==k else bool(final & (1<<x))
            if not c and accepting(qa) and accepting(qb):
                self.accept.add(state)
            for d in range(2):
                successors=[]
                for a,b in product(range(2),repeat=2):
                    if not less and a>b:
                        continue
                    cin=d+2*c-a-b
                    if cin in (0,1):
                        successors.append((states[qa][a],states[qb][b],cin,less or a<b))
                self.transitions[d][state]=successors
        self.memo = {}

    def step(self, vector, d):
        key=vector,d
        if key not in self.memo:
            nxt={}
            for state,count in vector:
                for u in self.transitions[d][state]:
                    nxt[u]=min(4,nxt.get(u,0)+count)
            self.memo[key]=tuple(sorted(nxt.items()))
        return self.memo[key]

    def read(self, vector, digits):
        for d in digits:
            vector=self.step(vector, int(d))
        return vector

    def value(self, vector):
        return min(4,sum(v for state,v in vector if state in self.accept))


def ray(c):
    for upper in range(1,16):
        start=bin(upper)[2:]
        for loop in ('0','1','01','10','001','011','100','110'):
            states=[]
            seen={}
            v=c.read(c.initial,start)
            while v not in seen:
                seen[v]=len(states);states.append(v)
                v=c.read(v,loop)
            first=seen[v]
            for tailval in range(16):
                tail=bin(tailval+1)[3:]
                for j in range(first,len(states)):
                    y=c.value(c.read(states[j],tail))
                    if y in (1,4):
                        # These two values imply an unbounded set of digit words.
                        return dict(prefix=start+loop*j,repeat=loop*(len(states)-first),
                                    suffix=tail,truncated_count=y)
    return None


def direct_crosscheck(graph, final, zero, counter, limit=127):
    marks = [0] if zero else []
    for n in range(1,limit+1):
        state=0
        for d in bin(n)[3:]:
            state=graph[state][int(d)]
        if final & (1<<state):
            marks.append(n)
    truth=Counter(a+b for i,a in enumerate(marks) for b in marks[i:] if a+b<=limit)
    for n in range(limit+1):
        actual=counter.value(counter.read(counter.initial,bin(n)[2:]))
        assert actual==min(4,truth[n])


def reachable_cap(counter):
    first=counter.read(counter.initial,'1')
    pending=deque([first]);seen={first}
    maxval=counter.value(counter.read(counter.initial,'0'))
    while pending:
        v=pending.popleft()
        maxval=max(maxval,counter.value(v))
        for d in (0,1):
            q=counter.step(v,d)
            if q not in seen:
                seen.add(q);pending.append(q)
        # A resource bound; all reported certificates finish below it.
        if len(seen)>1200:
            raise ValueError('incomplete closure')
    return maxval,len(seen)


def census():
    totals=[]
    certs=[]
    for k in range(1,5):
        row=Counter()
        for g in graphs(k):
            row['bfs_graphs'] += 1
            for f in range(1<<k):
                if not minimal(g,f):
                    continue
                row['minimal_suffix_languages'] += 1
                if degree(g,f)!=2:
                    continue
                row['degree_two']+=1
                for zero in [False,True]:
                    w=prefix_failure(g,f,zero)
                    if w is not None:
                        row['finite_global_cap_failures']+=1
                    c=PairCounter(g,f,zero)
                    direct_crosscheck(g,f,zero,c)
                    closure=None
                    if w is None:
                        true_cap,visits=reachable_cap(c)
                        assert true_cap<=3
                        closure=dict(exact_global_cap=true_cap,reachable_positive_word_states=visits)
                        row['exact_global_cap_'+str(true_cap)]+=1
                    r=ray(c)
                    if r is None:
                        row['unresolved']+=1
                    else:
                        # Recheck the certificate as a fixed point before the suffix.
                        v=c.read(c.initial,r['prefix'])
                        assert c.read(v,r['repeat'])==v and r['repeat']
                        assert c.value(c.read(v,r['suffix']))==r['truncated_count']
                        row['singleton_ray' if r['truncated_count']==1 else 'four_or_more_ray']+=1
                    certs.append(dict(graph=g,final_mask=f,zero=zero,ray=r,
                                      finite_four_witness=w,closure=closure))
        totals.append(dict(states=k,**row))
    return dict(cutoff_marks=8191,direct_pair_total_range=[0,127],totals=totals,certificates=certs)

if __name__=='__main__':
    print(json.dumps(census(),separators=(',',':')))
