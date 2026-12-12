"""Check the exponent comparisons by exact rational arithmetic."""
from fractions import Fraction as Q
import json


def main():
    codegrees = overlaps = short = 0
    for ell in range(2, 201):
        a = Q(ell-1, 2*ell-1)
        L = ell+1
        b = Q(L, 2*L-1)
        delta = b-a
        eps = Q(1, 100*L**3)
        assert 4*a > 1 and 0 < eps < delta/2
        for j in range(2, 2*ell+1):
            codegrees += 1
            assert 2*ell-j - 2*(ell-j//2) <= 0
            if j <= ell:
                assert 2*ell-j - 2*(ell-1) <= 0
        for j in range(2, 2*L):
            overlaps += 1
            left = L - (j+1)//2
            ex = L+left-(4*L-j-1)*b
            assert ex == Q(L*(j-1)-(2*L-1)*((j+1)//2), 2*L-1)
            assert ex+(4*L-j-1)*eps < 0
            if j <= L:
                ex = L+(L+1-j)-(4*L-j-1)*b
                assert ex == Q((L-1)*(1-j), 2*L-1)
                assert ex+(4*L-j-1)*eps < 0
        for c in range(1, L):
            short += 1
            ex = c-(L+c-1)*b
            assert ex == Q((L-1)*(c-L), 2*L-1)
            assert ex+(L+c-1)*eps < 0
        assert L-1-(2*L-2)*(b-eps) < 0
        assert L-(2*L-1)*(b-eps) > 0
        q = Q(ell, 2*ell+1)
        assert q == 1-b
        assert a/q == 1-Q(1, ell*(2*ell-1))
        assert 1-a/ell == 1-Q(ell-1, ell*(2*ell-1))
        assert Q(1,3)-Q(1,3*2) == Q(1,6)
        # Linearization on a single half of a symmetric parent.
        pexp = Q(1, 2*ell-1)-eps
        assert 1-2*ell*pexp < 0 < 1-(2*ell-1)*pexp
    print(json.dumps(dict(ell_min=2, ell_max=200, induced_codegrees=codegrees,
                          overlaps=overlaps, shorter_difference_patterns=short), indent=2))


if __name__ == '__main__':
    main()
