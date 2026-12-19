"""Axis tests for cap three and two or three singleton targets."""
from collections import Counter
from itertools import combinations_with_replacement as cwr
from math import gcd
from check import powers, ternary
if not __debug__:
    raise RuntimeError('Keep assertions enabled.')


def bitset(values):
    return sum(1<<x for x in set(values))


def add(state, t):
    a,f,s,u=state
    a |= 1<<t
    jump=a<<t
    if jump&u:
        return None
    return (a, f|jump, s|(f&jump), u|(s&jump))


def initial(q):
    return 1|(1<<q), 1|(1<<q)|(1<<(2*q)), 0, 0


def positions(U):
    while U:
        j=U&-U
        yield j.bit_length()-1
        U ^= j


def small_axis(q, limit=500):
    """Least positive q, extra singleton at most 125q, also at most 125 for q>=4."""
    bound=125*q if q<4 else 64 if q==4 else 26 if q<=8 else 13
    horizon=limit*q
    # For a reduced denominator q>1, the extra singleton has to be
    # a padded positive mark coprime to q.
    extra=bitset(i for i in range(q+1,bound+1) if gcd(i,q)==1)
    canonical=bitset(q*(x//2) for x in ternary(128))
    special_atoms=[1,3]+[4*x for x in powers(60)]
    special=bitset([0]+[x+y for x,y in cwr(special_atoms,2) if x+y<=60])
    nodes=0
    survivors=Counter()
    def search(state, t, budget):
        nonlocal nodes
        nodes+=1
        a,f,s,u=state
        possible=(f^u)
        if budget==0:
            possible=(possible|extra)&((1<<(bound+1))-1)
        eligible=possible>>t
        while eligible:
            step=(eligible&-eligible).bit_length()-1
            t+=step
            if t>horizon:
                break
            b=1<<t
            present=f&b
            if present or extra&b:
                nxt=add(state,t)
                if nxt is not None:
                    search(nxt,t+1,budget if present else t)
            if present and not s&b:
                if budget or q>1:
                    return
                search(state,t+1,-t)
                return
            eligible >>= step+1
            t+=1
        if budget:
            if q==1 and budget==-2:
                assert a==3
                survivors['terminal']+=1
            elif a&((1<<(64*q+1))-1)==canonical:
                survivors['standard']+=1
            elif q==2 and budget==5 and a&((1<<61)-1)==special:
                survivors['exceptional']+=1
            else:
                raise AssertionError((q,budget,list(positions(a))[:28]))
    search(initial(q),q+1,0)
    print('q',q,'states',nodes,'survivors',dict(survivors),flush=True)
    return nodes


def rectangle(width,height,slope,expected):
    """Two unaffected coordinates. Linear encoding has no carries."""
    stride=2*height+1
    first=add(initial(1),stride)
    layout=sorted((i+slope*j, i*stride+j)
                  for i in range(width+1) for j in range(height+1) if i+j>=2)
    order=[t for _,t in layout]
    nodes=0
    def visit(state,n):
        nonlocal nodes
        nodes+=1
        _,f,s,u=state
        for k in range(n,len(order)):
            t=order[k]
            b=1<<t
            if f&b and not u&b:
                nxt=add(state,t)
                if nxt is not None:
                    visit(nxt,k+1)
                if not (s&b):
                    return
        raise AssertionError('Surviving two-generator pattern')
    visit(first,0)
    assert nodes==expected
    print(f'Rectangle {width} by {height}. {nodes:,} insertion states.')


def canonical():
    """Use the two-singleton recurrence only through 125 in unit spacing."""
    states=[(0,1)]
    for i in range(2,126):
        after=[]
        for a in states:
            c=sum(i-x in a for x in a if 2*x<=i)
            if c in (0,2,3):
                after.append(a)
            if c in (1,2):
                after.append(a+(i,))
        states=after
    ref={x//2 for x in ternary(128)}
    assert len(states)==24
    assert all({x for x in a if x<=64}==ref for a in states)
    print('24 possible beginnings through 125, all identical through 64.')


def slice_test(base,old,limit,required):
    """A mixed slice has no singletons except possibly at the origin."""
    states=[(0,)] if required else [(),(0,)]
    for i in range(1,limit+1):
        after=[]
        for a in states:
            c=old[i]+sum(i-x in base for x in a)
            if c in (0,2,3):
                after.append(a)
            if c in (1,2):
                after.append(a+(i,))
        if not after:
            return i
        states=after
    return states


def surfaces():
    s={x//2 for x in ternary(128)}
    z=Counter()
    assert slice_test(s,z,64,True)==[(0,1,4,13,40)]
    t=(0,1,4,13,40)
    assert slice_test(s,Counter(a+b for a in t for b in t),64,False)==5
    assert slice_test(s,Counter(a+b for a,b in cwr(t,2)),64,False)==[(0,3,12,39)]
    assert slice_test(s,Counter(a+b for a in t for b in (0,3,12,39)),64,False)==42
    atoms=[1,3]+[4*x for x in powers(60)]
    special={0}|{x+y for x,y in cwr(atoms,2)}
    assert slice_test(special,z,60,True)==60
    print('Mixed layers. Two forced lists verified, extinction at coordinates 5, 42 and 60.')


def examples():
    atoms=[1,3]+[4*x for x in powers(3**10)]
    marks={0}|{x+y for x,y in cwr(atoms,2)}
    counts=Counter(x+y for x,y in cwr(marks,2))
    assert max(counts.values())==3
    assert sorted(t for t,c in counts.items() if c==1 and t<=3**10)==[0,2,5]
    pairs=0
    for d in range(1,9):
        # Base 500 blocks prevent carries in sums of four tokens up to 81.
        tokens=[3**j*500**i for i in range(d) for j in range(5)]
        a={0}|{x+y for x,y in cwr(tokens,2)}
        counts=Counter(x+y for x,y in cwr(a,2))
        assert max(counts.values())==3
        lows=[x for x in tokens if x%3]  # 500 is coprime to 3
        assert len(lows)==d
        expected={0}|{x+y for x,y in cwr(lows,2)}
        # Check the range with no high-boundary artifacts in any block.
        def interior(n):
            while n:
                n,x=divmod(n,500)
                if x>=243:
                    return False
            return True
        assert {n for n,c in counts.items() if c==1 and interior(n)}==expected
        assert len(expected)==1+d*(d+1)//2
        pairs+=sum(counts.values())
    print(f'Explicit examples. Three-singleton case through 59049, {pairs:,} pairs across eight dimensions.')


if __name__=='__main__':
    canonical()
    rectangle(64,3,4,83769)
    rectangle(26,4,4,185330)
    rectangle(13,8,1,205936)
    surfaces()
    examples()
    states=sum(small_axis(q) for q in range(1,13))
    assert states==21018807
    print('Rational axis search states',states)
