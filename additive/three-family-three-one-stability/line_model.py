"""Exact row-cover checks on finite Singer and Bose--Chowla parents.

Field elements in the arithmetic helper are primitive-element log indices:
-1 is field zero; this program uses None for projective infinity.
"""


def get_line(f, q, family):
    period = f.period
    if family == "bose":
        v = period
        shift = -f.sub(1, q) % period
        marks = sorted(f.add(1, t) for t in [-1, *range(0, period, period // (q-1))])
        coordinate = {s: (s + shift) % period for s in marks}
        points = [*coordinate.values(), None]
        def coefficients(delta, L):
            first = -((L + 1) * shift + delta) % period
            return first, q * first % period
    else:
        v = q*q + q + 1
        marks = [s for s in range(v)
                 if f.add(f.add(s, q*s % period), q*q*s % period) == -1]
        coordinate = {s: f.neg((s - q*q*s) % period) for s in marks}
        points = list(coordinate.values())
        def coefficients(delta, L):
            sign = (L + 1) * f.minus
            return ((q*q - 1)*delta - sign) % period, ((q*q - q)*delta - sign) % period
    assert len(set(points)) == q + 1
    return v, marks, coordinate, points, coefficients


def coprime_polynomials(f, a, b):
    def strip(poly):
        while poly and poly[-1] == -1:
            poly.pop()
        return poly
    a, b = strip(list(a)), strip(list(b))
    while b:
        while a and len(a) >= len(b):
            multiple = (a[-1] - b[-1]) % f.period
            offset = len(a) - len(b)
            for i, coefficient in enumerate(b):
                a[offset + i] = f.sub(a[offset + i], f.mul(multiple, coefficient))
            strip(a)
        a, b = b, a
    return len(a) == 1


