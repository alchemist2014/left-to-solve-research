"""Exact test of the asymptotic slope and the stable remainder for each fixed offset."""
from fractions import Fraction
import json


def bits(n, b):
    return sum(b**i for i in range(n.bit_length()) if n>>i & 1)


def check():
    comparisons = 0
    examples = []
    for k in range(7):
        h = 1 << k
        b = 1 << h
        t = int(''.join(str(x.bit_count()%2) for x in range(h)),2)
        p = b-1-2*t
        slope = Fraction(t,b-1)+p*(Fraction(1,b*b)+Fraction(1,b*(b*b-1)))
        for c in range(0,129,2):
            old_remainder = None
            for d in range(15,68,2):
                q = (1 << d)+1
                a = ((1 << (d-1))-1)//3-c
                y = (q-a)//2
                assert y-1 == 5*(1<<d)//12+c//2
                u = 1+t*((b**d-1)//(b-1))+p*bits(y-1,b)
                remainder = u - slope*(b**d+1)
                assert old_remainder in (None,remainder)
                old_remainder = remainder
                comparisons += 1
        examples.append(dict(k=k,numerator=slope.numerator,denominator=slope.denominator))
    return dict(rational_comparisons=comparisons,examples=examples)

if __name__ == '__main__':
    print(json.dumps(check(),indent=2))
