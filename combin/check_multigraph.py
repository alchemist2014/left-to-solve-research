"""Count distinct unoriented circuits by labeled-edge inventory, then find extremizers."""
import argparse
from pathlib import Path


def count_layers(limit):
    # Only layers of total degrees n-1 through n-4 occur in the derivative identity.
    cache = [{(0, 0, 0): 0}, {}, {}, {}, {}]
    yield 0, cache[0]
    def value(a, b, c):
        return cache[(a+b+c) % 5][tuple(sorted((a, b, c)))]

    for total in range(1, limit + 1):
        layer = {}
        for c in range(total // 3 + 1):
            for b in range(c, (total - c) // 2 + 1):
                a = total - b - c - 1
                count = value(a,b,c) + a + b*c
                if a >= 2:
                    count += a*(a-1)*(value(a-1,b,c)-value(a-2,b,c))
                if b >= 2:
                    count += b*(b-1)*(value(a+1,b-2,c)-value(a,b-2,c))
                if c >= 2:
                    count += c*(c-1)*(value(a+1,b,c-2)-value(a,b,c-2))
                if a*b*c:
                    count += 2*a*b*c*(value(a,b-1,c-1)-value(a-1,b-1,c-1))
                layer[c,b,a+1] = count
        cache[total%5] = layer
        yield total,layer


def direct_circuits(a,b,c):
    graph = []
    for edge, times in zip(((0,1),(0,2),(1,2)), (a,b,c)):
        graph.extend([edge] * times)
    by_length = [0] * (len(graph)+1)

    def visit(start, current, used, length):
        if length >= 2 and current == start:
            by_length[length] += 1
        for i, edge in enumerate(graph):
            if not (used >> i & 1) and current in edge:
                visit(start, sum(edge)-current, used | (1<<i), length+1)

    for start in range(3):
        visit(start,start,0,0)
    assert all(v % (2*l)==0 for l,v in enumerate(by_length) if l)
    return sum(v//(2*l) for l,v in enumerate(by_length) if l)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--limit',type=int,default=180)
    args=p.parse_args()
    reference = {int(i):int(v) for line in Path('A263104-b.txt').read_text().splitlines()
                 if line.strip() and not line.startswith('#') for i,v in [line.split()]}
    trials=0
    eligible=0
    ties=[]
    fail=[]
    close=[]
    checked_reference=0
    for n,layer in count_layers(args.limit):
        if n <= 8:
            for triple,count in layer.items():
                assert count == direct_circuits(*triple),triple
                trials+=1
        if n < 3:
            continue
        pairs=[(count,t) for t,count in layer.items() if t[0]>0]
        eligible+=len(pairs)
        count,triple=min(pairs)
        if sum(other==count for other,t in pairs)!=1: ties.append((n,triple))
        for i,value in enumerate(triple):
            j=3*n+i
            if j in reference:
                assert value==reference[j],(n,j,triple)
                checked_reference+=1
            if j>=65 and (j+4*(j%3)-1)//9 != value: fail.append((n,j,triple))
        if n in [20,21,22,23,24,60,90,args.limit]: close.append((n,triple))
    print('triples independently checked against labeled-trail DFS through total 8:',trials)
    print('OEIS b-file entries checked:',checked_reference,'of',len(reference))
    print('positive sorted triples:',eligible,'edge range:',(3,args.limit))
    print('minimizer samples:',close,'ties:',ties[:5],'formula exceptions:',fail[:10])


if __name__=='__main__':
    main()
