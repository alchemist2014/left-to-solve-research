"""Exact geometry independent of the marginal and diagonal CDF calculation."""
from fractions import Fraction as F
from itertools import product

SQUARE = [(0,0),(1,0),(1,1),(0,1)]


def vote(a,b):
    # Distance preference is a half-plane. Clip the square, then integrate
    # 2x over its counterclockwise fan of triangles with apex at the origin.
    def side(point):
        return sum((point[i]-b[i])**2-(point[i]-a[i])**2 for i in range(2))
    polygon = []
    for v,w in zip(SQUARE,SQUARE[1:]+SQUARE[:1]):
        sv, sw = side(v), side(w)
        if sv >= 0:
            polygon.append(v)
        if sv*sw < 0:
            t = sv/(sv-sw)
            polygon.append(tuple(v[i]+t*(w[i]-v[i]) for i in range(2)))
    total = F(0)
    for v,w in zip(polygon,polygon[1:]+polygon[:1]):
        total += F((v[0]*w[1]-v[1]*w[0])*(v[0]+w[0]),3)
    return total


def diagonal(s):
    if s <= 1:
        return s**3/3
    return s-F(2,3)-(s-1)**3/3


def shares(a,b,h):
    x,y,z = (a+h,b+h),(a-h,b+h),(a-h,b-h)
    return vote(x,y),vote(y,z),vote(z,x)


if __name__ == '__main__':
    example = shares(F(7,10),F(49,100),F(1,10))
    assert example == (F(51,100),F(51,100),F(521047,1000000))
    menus = cycles = 0
    for i,j in product(range(1,20),repeat=2):
        a,b = F(i,20),F(j,20)
        for h in (F(1,50),F(1,25)):
            v = shares(a,b,h)
            assert v == (1-a*a,1-b,diagonal(a+b))
            menus += 1
            cycles += min(v) > F(1,2) or max(v) < F(1,2)
    print(menus,'menus checked;',cycles,'strict cycles on this grid;',example)
    base = [(F(4,5),F(59,100)),(F(3,5),F(59,100)),(F(3,5),F(39,100))]
    worst = F(1)
    for shifts in product((-1,0,1),repeat=6):
        x,y,z = [tuple(pt[i]+F(shifts[2*k+i],1000) for i in range(2)) for k,pt in enumerate(base)]
        worst = min(worst,vote(x,y),vote(y,z),vote(z,x))
    assert worst > F(1,2)
    print('729 perturbed elections all cycle; smallest winning share',float(worst))
