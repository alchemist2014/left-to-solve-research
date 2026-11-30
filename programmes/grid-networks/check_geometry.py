"""Exact algebra for the sharp topology, the 17 by 17 comparison and a finite sweep."""
from itertools import product
import sympy as sp

vec = sp.Matrix
root3 = sp.sqrt(3)
v = vec([1+root3, 4+2*root3])
rotation = vec([[1, -root3], [root3, 1]])/2
w = rotation*v
norm2 = sp.expand(v.dot(v))
assert norm2 == 32 + 18*root3
assert sp.expand(w.dot(w) - norm2) == sp.expand((v-w).dot(v-w) - norm2) == 0

A, B, C = vec([1, 1]), vec([1, 2]), vec([3, 1])
O = vec([sp.Rational(5, 2)] * 2)
inverse = vec.hstack(v, w).inv()
alpha, beta = (inverse*(B-A)).applyfunc(sp.simplify)
gamma, delta = (inverse*(O-C)).applyfunc(sp.simplify)
F = (A + alpha*v).applyfunc(sp.simplify)
U = (C + delta*w).applyfunc(sp.simplify)
lam = sp.simplify((U-F)[0]/(v-w)[0])
assert (U-F-lam*(v-w)).applyfunc(sp.simplify) == sp.zeros(2, 1)
assert all(t > 0 for t in (alpha, beta, gamma, delta, lam))
assert sp.simplify(alpha+beta+gamma+delta+lam) == sp.Rational(1, 2)
assert 1 < F[0] < 2 and 1 < F[1] < 2 and 2 < U[0] < 3 and 1 < U[1] < 2

# The only non-unit leaf force is -w/|v| - (1,0).
assert w[0] < 0 and sp.simplify(4*w[0]**2-norm2) > 0 and w[1] > 0
assert (2*((O-A).dot(v)+(B-C).dot(w))-norm2).simplify() == 0
assert (161*sp.sqrt(2) < 85*(1+root3)) == True

# In rotated integer coordinates every edge of the explicit n=17 tree
# has length 1/sqrt(2). Verify incidence and connectivity separately.
edges = []
for d in range(-16, 17, 2):
    edges.extend([((s,d),(s+1,d)) for s in range(abs(d), 34-abs(d))])
edges.extend([((17,d),(17,d+1)) for d in range(-16,16)])
vertices = {p for edge in edges for p in edge}
assert len(edges) == 322 and len(vertices) == 323
neighbors = {p: [] for p in vertices}
for a, b in edges:
    assert sum((x-y)**2 for x,y in zip(a,b)) == 1
    neighbors[a].append(b)
    neighbors[b].append(a)
seen = set()
pending = [next(iter(vertices))]
while pending:
    p = pending.pop()
    if p not in seen:
        seen.add(p)
        pending.extend(neighbors[p])
assert seen == vertices

for n in range(3, 129):
    offsets = range(-2*((n-1)//2), 2*((n-1)//2)+1, 2)
    coeff = sum(n-abs(d) for d in offsets) + max(offsets)
    assert coeff == ((n*n+1)//2 + n-1 if n%2 else n*n//2+n-2)
    # All critical points for the center difference occur at integers.
    for z2 in range(-2*(n-1), 2*(n-1)+1):
        assert any(abs(z2-2*d) <= 2 for d in offsets)
    if n >= 6:
        q = (n+1)//2
        sites = list(product([min(2*i+1, n-1) for i in range(q)], repeat=2))
        # Independent Prim calculation is only needed for the exceptional size.
        if n == 7:
            connected = {sites[0]}
            cost = 0
            while len(connected) < len(sites):
                squared, added = min(((x-u)**2+(y-vv)**2,(u,vv))
                                     for x,y in connected for u,vv in sites if (u,vv) not in connected)
                assert squared in (1, 4)
                cost += 1 if squared == 1 else 2
                connected.add(added)
            assert cost == 23
        else:
            cost = (q+1)*(n-2)
        assert 2*cost**2 < (n*(n-2))**2
print('Verified exact lengths, directions and cell membership; finite sweep n=3,...,128.')
