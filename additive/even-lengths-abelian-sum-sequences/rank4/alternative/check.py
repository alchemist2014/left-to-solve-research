"""Find signed four-point plane supports and verify every ordinary strict pair count."""
from itertools import product
from random import Random
import json


def parity(x):
    return x.bit_count() % 2


def affine_space(equations, n):
    rows = {}
    for mask, rhs in equations:
        while mask:
            i = mask.bit_length()-1
            if i not in rows:
                rows[i] = mask, rhs
                break
            mask ^= rows[i][0]
            rhs ^= rows[i][1]
        else:
            if rhs:
                return None

    def lift(mask, affine):
        for i in sorted(rows):
            m, rhs = rows[i]
            if parity(m & mask) ^ (affine*rhs):
                mask |= 1 << i
        return mask
    return (lift(0, 1), [lift(1 << i, 0) for i in range(n) if i not in rows])


def run():
    row_funcs = {}
    for j in range(1, 16):
        free = [i for i in range(4) if i != j.bit_length()-1]
        for z in range(16):
            m = 1+sum(((z >> i) & 1) << (k+1) for k, i in enumerate(free))
            row_funcs[j, z] = (m << (4*j-4)) if not parity(z & j) else 0
    eq = []
    for z in range(16):
        for axis in (0, 1, 2, 4, 8):
            eq.append((sum(row_funcs[j,z] for j in range(1, 16) if not axis or axis & j),
                       int(axis == 0)))
    solution = affine_space(eq, 60)
    if solution is None:
        return dict(reason='support linear system inconsistent')
    origin, basis = solution
    rng = Random(48620)
    for trial in range(4096):
        candidate = origin
        for direction in basis:
            if rng.getrandbits(1):
                candidate ^= direction
        planes = [[z for z in range(16) if parity(candidate & row_funcs[j,z])]
                  for j in range(1,16)]
        if any(len(row) != 4 for row in planes):
            continue
        edges = [(j,z) for j,row in enumerate(planes,1) for z in row]
        eq = []
        for j,row in enumerate(planes,1):
            geo = sum((j & z).bit_count()//2 for z in row) % 2
            eq.append((sum(1 << i for i,(k,z) in enumerate(edges) if j == k), 1 ^ geo))
        for z in range(16):
            group = [i for i,(j,w) in enumerate(edges) if w == z]
            assert len(group)%2
            eq.append((sum(1 << i for i in group), ((len(group)-1)//2)%2))
        sign_solution = affine_space(eq, len(edges))
        if sign_solution is None:
            continue
        s = sign_solution[0]
        physical = list(product(range(4), repeat=4))
        f = {}
        for x in physical:
            z = sum((a%2) << i for i,a in enumerate(x))
            u = sum((a//2) << i for i,a in enumerate(x))
            total = 64 + (15 if z == 0 else -1)
            total += sum((-1)**(((s >> i)&1) ^ parity(j & u))
                         for i,(j,w) in enumerate(edges) if w == z)
            assert total % 4 == 0
            f[x] = total//4
        assert min(f.values()) >= 0 and sum(f.values()) == 4096
        raw = {}
        for i,x in enumerate(physical):
            for y in physical[:i+1]:
                z = tuple((a+b)%4 for a,b in zip(x,y))
                val = f[x]*f[y] if x != y else f[x]*(f[x]-1)//2
                raw[z] = raw.get(z,0) + val
        assert len(raw) == 256 and set(raw.values()) == {32760}
        return dict(trial=trial+1, variables=60, support_affine_dimension=len(basis),
                    sign_affine_dimension=len(sign_solution[1]), planes=planes,
                    negative_signed_edges=[edges[i] for i in range(len(edges)) if s >> i & 1],
                    multiplicities_lex=list(f.values()), exact_sum=4096, exact_pairs_per_residue=32760)
    return dict(reason='no solution in sampled supports', dimension=len(basis))


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
