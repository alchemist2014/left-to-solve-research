"""Build projective Singer examples and independently enumerate trims and cuts."""
from bisect import bisect_left
from itertools import combinations_with_replacement
from math import isqrt
import json


class Field:
    """A prime field or a binary polynomial quotient with verified multiplication."""
    binary = {8: 0b1011, 16: 0b10011, 32: 0b100101,
              64: 0b1000011, 128: 0b10000011, 256: 0b100011101}

    def __init__(self, q):
        self.q = q
        self.mod = self.binary.get(q)
        self.times = [[self.product(a,b) for b in range(q)] for a in range(q)]
        assert all(set(row) == set(range(q)) for row in self.times[1:])

    def plus(self,*terms):
        if self.mod is None:
            return sum(terms) % self.q
        value = 0
        for term in terms:
            value ^= term
        return value

    def product(self, a,b):
        if self.mod is None:
            return a*b % self.q
        value=0
        while b:
            if b&1:
                value ^= a
            a <<= 1
            if a & self.q:
                a ^= self.mod
            b >>= 1
        return value

    def singer(self):
        # Try X^3=bX+c. Verify irreducibility and full projective order of X.
        q, times, add = self.q, self.times, self.plus
        v = q*q+q+1
        for b in range(1,q):
            for c in range(1,q):
                if any(times[x][times[x][x]] == add(times[b][x],c) for x in range(q)):
                    continue
                u,y,w = 1,0,0
                marks=[0]
                for i in range(1,v+1):
                    u,y,w = times[c][w],add(u,times[b][w]),y
                    if (y,w)==(0,0):
                        break
                    if w==0:
                        marks.append(i)
                if i == v:
                    assert u and not y and not w
                    assert len(marks)==q+1 and {0,1,3}<=set(marks)
                    return b,c,marks
        raise ValueError(q)


def sidon(marks):
    return len({x+y for x,y in combinations_with_replacement(marks,2)}) == len(marks)*(len(marks)+1)//2


def trims(a, k):
    length = a[-1]-a[0]+1-k
    return [len(a) - (bisect_left(a,start+length)-bisect_left(a,start))
            for start in range(a[0],a[0]+k+1)]


def best_cyclic_span(a,v):
    return min(max((x-y)%v for x in a) for y in a)


def check(q):
    field = Field(q)
    b,c, p=field.singer()
    v=q*q+q+1
    assert len({(x-y)%v for x in p for y in p if x!=y}) == v-1
    long = sorted((x-1)%v for x in p)
    assert {0,2,v-1} <= set(long)
    duplicated = long+[v]
    assert sidon(duplicated)
    losses=trims(duplicated,3)
    assert min(losses)==2
    shortened=best_cyclic_span(long,v)
    assert 2*(v-shortened)>=3*q+2
    answer={'q':q,'cubic_b_c':[b,c],'length_modulus':v,
            'all_three_trim_losses':losses,'largest_cyclic_gap':v-shortened}
    if q & (q-1):
        return answer
    checked_windows=re_embeddings=0
    examples=[]
    point_set=set(p)
    for k in range(4,q+1):
        r=(k.bit_length()-1)//2
        a=(1<<r)-1
        assert {(1<<j)-1 for j in range(2*r)}<=point_set
        marks=sorted((x-a)%v for x in p)
        assert marks[0]==0
        assert v-marks[-1] <= (1<<(r-1))
        all_losses=trims(marks,k)
        assert min(all_losses)>=r
        for start in range(k+1):
            # Compare the bisection to enumerating the marks directly.
            end=start+marks[-1]-k
            assert all_losses[start]==sum(not start<=x<=end for x in marks)
        assert shortened<=marks[-1]-k
        checked_windows+=len(all_losses)
        re_embeddings+=1
        if k&(k-1)==0:
            examples.append([k,r,min(all_losses)])
    answer.update(checked_window_placements=checked_windows,
                  full_size_re_embeddings=re_embeddings,dyadic_examples=examples)
    return answer


if __name__=='__main__':
    print(json.dumps([check(q) for q in (2,3,5,7,8,11,13,16,17,19,23,29,31,32,64,128,256)],indent=2))
