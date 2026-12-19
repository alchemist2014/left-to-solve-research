"""Finite checks of the face selection and the final graph inequality."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def level(v):
    return max(j for j, x in enumerate(v) if x)


def verify(points):
    d = len(points[0])
    layers = [set() for _ in range(d)]
    for v in points:
        j = level(v)
        assert v[j] > 0
        layers[j].add(tuple(Fraction(x, v[j]) for x in v))
    least = [min(layer, key=lambda v: v[::-1]) for layer in layers]
    conflicts = set()
    differences = defaultdict(set)
    for j, layer in enumerate(layers):
        for v, u in combinations(layer, 2):
            w = tuple(x-y for x, y in zip(v, u))
            k = level(w)
            assert k < j
            conflicts.add((k, j))
            differences[k].add(tuple(x/w[k] for x in w))

    # Coincident directions may occur at several positive scales.
    q = sum(tuple(Fraction(x, v[level(v)]) for x in v) == least[level(v)]
            for v in points)
    assert q+len(conflicts) <= len(points)
    tests = 0
    for bits in product([0, 1], repeat=d):
        if any(bits[i] and bits[j] for i, j in conflicts):
            continue
        f = []
        for j in range(d):
            if bits[j]:
                f.append(-dot(f, least[j]))
            else:
                f.append(1-min(dot(f, u) for u in layers[j] | differences[j]))
        for j, layer in enumerate(layers):
            for u in layer:
                assert dot(f, u) >= 0
                assert (dot(f, u) == 0) == bool(bits[j] and u == least[j])
        tests += 1
    return tests


def selections():
    # All subsets of the eleven optional vectors, with a full flag
    # supplied by three compulsory basis vectors.
    base = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    extra = [(2, 0, 0), (1, 1, 0), (-1, 1, 0), (2, 2, 0),
             (3, 2, 0), (1, 1, 1), (1, 0, 1), (0, 2, 2),
             (2, 3, 2), (-1, -2, 2), (-1, 1, 1)]
    cases = tests = 0
    for mask in range(1 << len(extra)):
        points = base+[v for i, v in enumerate(extra) if (mask >> i) & 1]
        tests += verify(points)
        cases += 1
    print(f"Flags. All {cases} configurations in dimension 3, {tests:,} independent subsets.")
    rng = Random(473602)
    for d in range(2, 9):
        for _ in range(25):
            points = set()
            for j in range(d):
                for _ in range(1+rng.randrange(6)):
                    points.add(tuple([rng.randint(-5, 5) for _ in range(j)] +
                                     [rng.randint(1, 5)]+[0]*(d-j-1)))
            verify(sorted(points))
    print("175 additional rational direction tests in dimensions 2 to 8.")


def graphs():
    # Vertex weights 1,3,4,5. A weight-one vertex conflicts with all.
    # For weights 3 and 4 the subgraph of independent pairs has no
    # edge on two threes, no triangle containing a three, and no K4.
    # Vertices of weight >=5 are optimally isolated in the conflict graph.
    for d in range(1, 33):
        optimum = 1+d*(d+1)//2
        for b in range(1, d+1):
            fixed = 1+(d-b)+(d*(d-1)-b*(b-1))//2
            for x in range(b+1):
                for y in range(b-x+1):
                    edges = x*(x-1)//2
                    if x:
                        edges += min(m+(y-m)*(y-m-1)//2 for m in range(y+1))
                    else:
                        edges += max(0, y-3)
                    value = fixed+3*x+4*y+5*(b-x-y)+edges
                    optimum = min(optimum, value)
        assert optimum == 1+min(5*d-4, d*(d+1)//2)
    print("Minimum of the derived lower estimates verified for dimensions 1 to 32.")


if __name__ == "__main__":
    selections()
    graphs()
