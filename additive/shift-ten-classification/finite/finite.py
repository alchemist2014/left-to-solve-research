"""Direct checks of two shorter unit-run criteria and the rank-six boundary."""
from math import gcd
from pathlib import Path
import json


def fold(x,N):
    return min(x % N, -x % N)


def length(a,N,first):
    classes = set(fold(x,N) for x in a)
    pos = set()
    while fold(first,N) in classes - pos:
        pos.add(fold(first,N))
        first *= 2
    return len(pos)


def any_run(a,N,even=False):
    return max(length(a,N,(2 if even else 1)*u) for u in range(1,N) if gcd(u,N)==1)


def exact(a,N):
    s = [0]
    for x in a:
        s += [(t+x) % N for t in s]
    return len(set(s))==len(s)


def orbits(n):
    name = f'rank{n}' + ('-full' if n==9 else '') + '.json'
    data = json.loads((Path(__file__).parent/'rank-nine'/name).read_text())
    N = 2**n+10
    M = N//2
    totals = dict(n=n,checked=len(data['orbits']),five_projected=0,three_even=0,four_physical=0,
                  nonimplications=[])
    for t in data['orbits']:
        assert exact(t,N)
        P,E,U = any_run(t,M),any_run(t,N,True),any_run(t,N)
        totals['five_projected'] += P>=5
        totals['three_even'] += E>=3
        totals['four_physical'] += U>=4
        assert (P<5 or E>=3) and (E<3 or U>=4)
        if U<4:totals['nonimplications'].append(dict(coins=t,projected=P,even=E,unit=U))
    return totals


def anchored(n):
    K=1<<(n-1)
    N=2*K+10
    full=(1<<N)-1
    def rot(m,x):
        return ((m<<x)&full)|(m>>(N-x))
    def add(allowed,x):
        return allowed & rot(allowed,x) & rot(allowed,N-x)
    allowed=full-1
    for x in (2,4,8,3,K+3):
        assert allowed & (1<<x)
        allowed=add(allowed,x)
    found=[]
    def extend(coins,possible,future):
        if len(coins)==n-5:
            assert exact([2,4,8,3,K+3]+coins,N)
            found.append(coins)
            return
        choices=possible & future
        while choices.bit_count()>=n-5-len(coins):
            bit=choices & -choices
            x=bit.bit_length()-1
            choices-=bit
            extend(coins+[x],add(possible,x),choices)
    extend([],allowed,(1<<(K+5))-2)
    base=[16<<i for i in range(n-5)]
    assert found==[base,base[:-1]+[base[-1]+3]]
    return dict(n=n,completions=found)


if __name__=='__main__':
    boundary=[]
    for t in ([2,3,4,8,19,35],[1,2,8,16,29,33]):
        assert exact(t,74)
        boundary.append(dict(coins=t,projected=any_run(t,37),even=any_run(t,74,True),unit=any_run(t,74)))
    assert boundary[0]['unit']<4 and boundary[0]['even']>=3
    assert boundary[1]['projected']>=5 and boundary[1]['even']<3
    print(json.dumps(dict(boundary=boundary,orbits=[orbits(n) for n in range(7,10)],
                          anchored=[anchored(n) for n in range(6,11)]),indent=2))
