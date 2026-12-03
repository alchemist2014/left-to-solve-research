"""Small primitive-polynomial finite fields for exact reference tests."""
from itertools import product


class Field:
    def __init__(self, p, degree):
        self.p=p
        self.order=p**degree
        self.period=self.order-1
        self.one=0  # indices are discrete logarithms; -1 encodes field zero
        one=(1,)+(0,)*(degree-1)
        for relation in product(range(p),repeat=degree):
            if not relation[0]:
                continue
            seq=[one]
            while len(seq)<=self.period:
                prev=seq[-1]
                out=tuple(((prev[i-1] if i else 0)-prev[-1]*relation[i])%p
                          for i in range(degree))
                if out==one or not any(out):
                    break
                seq.append(out)
            if len(seq)==self.period and out==one and len(set(seq))==self.period:
                break
        else:
            raise ValueError("primitive defining polynomial not found")
        self.seq=seq
        self.index={z:i for i,z in enumerate(seq)}
        self.seq.append((0,)*degree)
        self.index[self.seq[-1]]=-1
        self.minus=self.index[((-1)%p,)+(0,)*(degree-1)]
    def add(self,x,y):
        return self.index[tuple((a+b)%self.p for a,b in zip(self.seq[x],self.seq[y]))]
    def neg(self,x):
        return (x+self.minus)%self.period if x>=0 else -1
    def comp(self,x):
        return self.add(0,self.neg(x))
    def sub(self,x,y):
        return self.add(x,self.neg(y))
    def mul(self,x,y):
        return (x+y)%self.period if min(x,y)>=0 else -1
    def power(self,x,e):
        return (x*e)%self.period if x>=0 else -1
