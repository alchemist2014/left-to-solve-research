"""Small exact certificates for the two minimum-valuation obstruction steps."""
from itertools import product
import json


def direct_rank_five():
    q = 32
    # Global primitive energy in units of 1/q. Every zero-mean fiber
    # with a common residue costs at least k(q-k) in these units.
    allowance = 2*q
    baseline = 2*(q-2)
    rows = []
    for m in range(1, 16, 2):
        by_mod_four = []
        for parity in (1,3):
            possible = []
            for B in range(-31,32,2):
                k = (2*m*B)%q
                if B%4 == parity and k*(q-k)-baseline <= allowance:
                    possible.append(B)
            # Verifies existence of an actual 32-tuple of these values with
            # mean zero and the required sum of squares, up to permutations.
            solutions = []
            def visit(i, remaining, first, second, counts):
                if i == len(possible):
                    if remaining == 0 and first == 0 and second == q*(q-1):
                        solutions.append(counts)
                    return
                b = possible[i]
                for k in range(remaining+1):
                    if second+k*b*b <= q*(q-1):
                        visit(i+1, remaining-k, first+k*b, second+k*b*b, counts+[k])
            visit(0,q,0,0,[])
            by_mod_four.append(dict(mod_four=parity, allowed_column_values=possible,
                                    moment_histograms=len(solutions)))
        admissible = any(row['moment_histograms'] for row in by_mod_four)
        assert admissible == (m in (1,15))
        rows.append(dict(multiplier=m, survives=admissible, parities=by_mod_four))
    return rows


def check_sparse_walsh():
    tested = 0
    checks = 0
    for d in (2,3,4):
        q = 2**d
        for signs in product((1,-1), repeat=q-1):
            B = [0]+list(signs)
            stride = 1
            while stride < q:
                for j in range(0,q,2*stride):
                    for i in range(j,j+stride):
                        a,b = B[i],B[i+stride]
                        B[i],B[i+stride] = a+b,a-b
                stride *= 2
            assert sum(B) == 0 and sum(b*b for b in B) == q*(q-1)
            for s in range(2,d-1):
                lower = B[0]%(1 << s)
                if any(x%(1 << s) != lower for x in B):
                    continue
                bit = [((x-lower) >> s) & 1 for x in B]
                for constant in (0,1):
                    weight = sum(b^constant for b in bit)
                    assert weight == 0 or weight >= 1 << (d-s+1)
                for i in range(d):
                    for j in range(q):
                        if j & (1 << i):
                            bit[j] ^= bit[j ^ (1 << i)]
                assert all(not coefficient or j.bit_count() <= s-1
                           for j,coefficient in enumerate(bit))
                checks += 1
            tested += 1
    return dict(complete_lower_sign_profiles=tested, checking_first_discrepant_bits=checks)


if __name__ == '__main__':
    print(json.dumps(dict(rank_five=direct_rank_five(),RM=check_sparse_walsh()),indent=2))
