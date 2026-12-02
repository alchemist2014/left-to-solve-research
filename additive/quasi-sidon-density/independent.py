"""Exact checks of arbitrary thresholds on a finite family, and kernel periodization."""
import itertools
import json
from fractions import Fraction
from math import comb


def weighted_thresholds():
    # Write w_i=a_i/2 and 4g=t. The test below uses kappa <= pi/4 < 11/14,
    # from the density 1/(2 sqrt(x)) on (0,1). Replacing kappa by 11/14
    # strengthens the conclusion. Concavity between consecutive breakpoints
    # covers all real thresholds, and above the last the bound only increases.
    vectors = endpoints = fractional_thresholds = 0
    for width in range(1, 8):
        for weights in itertools.product(range(3), repeat=width):
            vectors += 1
            ordered = [
                sum(weights[i] * weights[s-i] for i in range(width) if 0 <= s-i < width)
                for s in range(2*width-1)
            ]
            mass = sum(weights)
            assert sum(ordered) == mass**2
            for t in sorted({0, *ordered}):
                endpoints += 1
                fractional_thresholds += int(t % 4 != 0)
                excess = sum(max(0, value-t) for value in ordered)
                # mass <= sqrt(14*width*t/11) + sqrt(excess), via integer squaring.
                remainder = 11*(mass**2-excess) - 14*width*t
                assert remainder <= 0 or remainder**2 <= 4*14*11*width*t*excess, (weights, t)
    return dict(weight_values=["0","1/2","1"], lengths=[1,7], vectors=vectors,
                breakpoints=endpoints, noninteger_g_breakpoints=fractional_thresholds,
                coverage="all real g >= 0 for each listed vector", stronger_constant="11/14")


def translated_kernel():
    # q is a mixture of uniforms on three translated intervals of length 2/5.
    # Evaluate the density of U*U*q*q by inclusion-exclusion for four boxes.
    ell = Fraction(2, 5)
    mixture = [(0, Fraction(1, 2)), (Fraction(1, 3), Fraction(1, 3)),
               (Fraction(3, 4), Fraction(1, 6))]
    knots = {}
    for a, mass_a in mixture:
        for b, mass_b in mixture:
            for i in range(3):
                for j in range(3):
                    knot = a+b+i+j*ell
                    factor = (-1)**(i+j)*comb(2,i)*comb(2,j)*mass_a*mass_b/(6*ell**2)
                    knots[knot] = knots.get(knot, 0)+factor

    def kernel(x):
        if x <= 0 or x >= max(knots):
            return 0
        return sum(factor*(x-knot)**3 for knot, factor in knots.items() if x > knot)

    boundaries = sorted({Fraction(0), Fraction(1), *(k % 1 for k in knots)})
    points = set(boundaries)
    for left, right in zip(boundaries, boundaries[1:]):
        points.update(left+(right-left)*j/5 for j in range(1, 5))
    width = max(knots).__ceil__()
    for x in points:
        translates = [kernel(x+s) for s in range(-1, width+1)]
        assert min(translates) >= 0 and sum(translates) == 1
    return dict(kernel="four-box convolution with an asymmetric rational mixture",
                polynomial_degree=3, period_pieces=len(boundaries)-1,
                sample_points=len(points), verification="four interior points per cubic piece plus all knots")


def constant_bounds(square, floor, scale):
    assert Fraction(floor, scale)**2 < square < Fraction(floor+1, scale)**2
    return [str(Fraction(floor,scale)), str(Fraction(floor+1,scale))]


if __name__ == "__main__":
    print(json.dumps(dict(
        threshold=weighted_thresholds(), periodization=translated_kernel(),
        cs_bound_interval=constant_bounds(Fraction(25,8),1767766952,10**9),
        tomar_bound_interval=constant_bounds(Fraction(4000,1337),1729674138,10**9)),
        indent=2, sort_keys=True))
