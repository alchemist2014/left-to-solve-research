"""Use forced partners of a uniquely occupied sum to prune the bounded-size search."""
import json


def search(p,cap):
    allbits=(1<<p)-1
    pairs=[[] for _ in range(p)]
    for x in range(p):
        for y in range(x,p):
            pairs[(x+y)%p].append((x,y))
    def add(state,x):
        a,b,c=state
        new=(((a<<x)|(a>>(p-x)))&allbits)|(1<<(2*x%p))
        if new&c:return None
        return (a|(1<<x),b|new,c|(b&new))
    start=(0,0,0)
    for x in (0,1,p-1):start=add(start,x)
    visited=set()
    found=[]
    def explore(state):
        a,b,c=state
        if a in visited:return
        visited.add(a)
        n=a.bit_count()
        unresolved=b^c
        if not unresolved:
            found.append([i for i in range(p) if a>>i&1])
            if n==cap:return
            for i in range(p):
                if a>>i&1:continue
                nxt=add(state,i)
                if nxt:explore(nxt)
            return
        if n==cap:return
        # Resolve any occupied odd-count target before exploring any unrelated mark.
        s=(unresolved&-unresolved).bit_length()-1
        for x,y in pairs[s]:
            cx=not (a>>x&1)
            cy=y!=x and not (a>>y&1)
            extra=int(cx)+int(cy)
            if not extra or n+extra>cap:continue
            nxt=add(state,x) if cx else state
            if nxt and cy:nxt=add(nxt,y)
            if nxt:explore(nxt)
    explore(start)
    return dict(prime=p,max_size=cap,states=len(visited),rooted_solutions=found)


if __name__=='__main__':
    print(json.dumps([search(p,8) for p in (47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127)],indent=2))
