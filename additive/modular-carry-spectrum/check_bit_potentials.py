"""Exact, deterministic-time verification with a rational cosine recurrence."""
from fractions import Fraction
from math import gcd, isqrt
import json


def verify(q):
    m = isqrt(q) | 1
    bound = q * m
    scale = (q + 4 * m) ** 2
    alpha = Fraction(scale - 4, scale)
    weight = Fraction(scale + 1, scale)
    # Symmetric eigenfunction on the interior, normalized at the middle edge.
    v = [0] * (q + 1)
    v[q // 2] = v[q // 2 + 1] = Fraction(1)
    for index in range(q // 2, 0, -1):
        v[index-1] = 2 * alpha * v[index] - v[index+1]
        v[q-(index-1)] = v[index-1]
    assert min(v) > 0
    full_boundary = v[0]
    v[0] = v[1] / alpha
    assert (m-1) * v[0] <= m * full_boundary
    valuations = [0] + [(c & -c).bit_length() - 1 for c in range(1, bound+1)]
    weights = [weight**i for i in range(max(valuations)+2)]
    # Put the potentials on one common integer denominator using known powers.
    from math import lcm
    potential_scale = lcm(*(x.denominator for x in v))
    tilt_scale = weights[-1].denominator
    level = [int(w*tilt_scale) for w in weights]
    base = [int(x*potential_scale) for x in v]
    # Submartingale: a Dirichlet profile vanishing at residue zero. Choose a
    # rational recurrence whose symmetric central join only increases the mean.
    beta = Fraction(q*q-5,q*q)
    subweight = Fraction(q*q+5,q*q)
    lower = [Fraction(0)] * (q+1)
    lower[1] = lower[q-1] = 1
    for j in range(1,q//2):
        lower[j+1] = 2*beta*lower[j] - lower[j-1]
        lower[q-j-1] = lower[j+1]
    for j in range(1,q):
        assert lower[j] > 0 and lower[j-1]+lower[j+1] >= 2*beta*lower[j]
    units = lcm(*(x.denominator for x in lower))
    low_base = [int(x*units) for x in lower]
    powers = [subweight**j for j in range(max(valuations)+2)]
    low_level = [int(x*powers[-1].denominator) for x in powers]
    counts = {'even_equalities': 0, 'odd_contractions': 0, 'bit_outcomes': 0}
    for phase in range(1,q):
        if gcd(phase,q) != 1:
            continue
        inverse = pow(phase,-1,q)
        # Generate residues by stepping over integer translates of the inverse.
        lifts = [inverse + q*j for j in range(-m-1,m+1)
                 if abs(inverse+q*j) <= bound and (inverse+q*j)%2]
        assert len(lifts) == m
        next_phase = 2*phase % q
        def potential(c,p,extra=0):
            return level[valuations[abs(c)]+extra]*base[(p*c)%q] if c else 0
        for c in range(-bound,bound+1):
            if not c:
                continue
            original = potential(c, phase)
            def subpotential(c,p,extra=0):
                return low_level[valuations[abs(c)]+extra]*low_base[(p*c)%q] if c else 0
            if c%2 == 0:
                assert potential(c//2, next_phase, 1) == original
                assert subpotential(c//2, next_phase, 1) == subpotential(c,phase)
                counts['even_equalities'] += 1
            else:
                total = lower_total = 0
                for sign in (-1,1):
                    for u in lifts:
                        after = (c+sign*u)//2
                        assert abs(after)<=bound
                        total += potential(after,next_phase,1)
                        lower_total += subpotential(after,next_phase,1)
                assert total < 2*m*original
                assert lower_total >= 2*m*subpotential(c,phase)
                counts['odd_contractions'] += 1
                counts['bit_outcomes'] += 2*m
    return {'q':q,'m':m,'cosine_substitute':str(alpha),'one_bit_weight':str(weight),
            'lower_profile_beta':str(beta),'lower_one_bit_weight':str(subweight),**counts}


if __name__ == '__main__':
    print(json.dumps([verify(q) for q in (7,9,11,15,19,21,29,31,43,49)],indent=2))
