"""Rational certificates for the weights and exponents in AVERAGED.md. Python 3."""
from fractions import Fraction as F
from math import cos, factorial, pi

HALF = 256
MESH = 2 * HALF


def trial_weight(p, count):
    """Floating point proposes mesh values. No floating result is assumed accurate."""
    w = [1.] * (MESH + 1)
    for _ in range(18):
        z = []
        for i in range(HALF + 1):
            values = []
            for j in range(p):
                a, r = divmod(i + j*MESH, p)
                value = (w[a]*(p-r)+w[a+1]*r)/p
                values.append(abs(cos(pi*(i+j*MESH)/(p*MESH)))*value)
            z.append(sum(sorted(values)[-count:])/count)
        w = [t/z[-1] for t in z + z[-2::-1]]
    return [F(round(t*10**10), 10**10) for t in w]


def atan_sum(d, n):
    return sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(n))


# Machin's identity. Even truncations lie below atan, odd ones above.
LOW = 16*atan_sum(5, 10)-4*atan_sum(239, 3)
HIGH = 16*atan_sum(5, 11)-4*atan_sum(239, 4)
if not F(31415926535, 10**10) < LOW < HIGH < F(22, 7):
    raise ArithmeticError("pi bracket")


def majorant(y):
    v = min(y, 1-y)*F(31415926535, 10**10)
    return sum((-1)**j*v**(2*j)/factorial(2*j) for j in range(9))


def certify(p, count, rate):
    w = trial_weight(p, count)
    if min(w) <= 0 or w != w[::-1] or len(w) != MESH+1:
        raise ArithmeticError("invalid weight")
    slope = max(abs(x-y) for x, y in zip(w, w[1:]))*MESH
    max_residual = -rate*max(w)
    for i in range(HALF + 1):
        values = []
        for j in range(p):
            a, r = divmod(i+j*MESH, p)
            val = ((p-r)*w[a]+r*w[a+1])/p
            values.append(val*majorant(F(i+j*MESH, p*MESH)))
        residual = sum(sorted(values)[-count:])/count-rate*w[i]
        max_residual = max(max_residual, residual)
    upper_pi = F(22, 7)
    curvature = (upper_pi**2*max(w)+2*upper_pi*slope)/(p*p)
    upper = max_residual+curvature/(8*MESH**2)
    if upper >= 0:
        raise ArithmeticError((p, count, upper))
    print(f"p={p} branches={count} rate={rate} residual <= {-int(-upper*10**10)}/10^10")


def log_interval(x):
    """Bounds on log(x) from the positive atanh series, for x >= 1."""
    if x < 1:
        raise ValueError(x)
    z = F(x-1, x+1)
    n = 48
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def verify_exponent(p, kappa_power, power, lam, digits):
    # alpha=log(2)/log(p), b=log(1/kappa)/(2*log(p*lambda/kappa)).
    lo, hi = log_interval(p)
    l2, h2 = log_interval(2)
    lu, hu = log_interval(1/kappa_power)
    lv, hv = log_interval((p*lam)**power/kappa_power)
    a1, a2 = l2/hi, h2/lo
    b1, b2 = lu/(2*hv), hu/(2*lv)
    if not 0 < b1 <= b2 < min(a1, F(1, 2)) or a2 >= 1:
        raise ArithmeticError("invalid optimization")
    lower = (a1-b2)/(1-b2)
    upper = (a2-b1)/(1-b1)
    if not F(digits, 10**9) < lower < upper < F(digits+1, 10**9):
        raise ArithmeticError("incorrect interval exponent")
    print(f"p={p} power={power} verified 0.{digits} < theta < 0.{digits+1}")


if __name__ == "__main__":
    for prime, kappa, lam, digits in (
            (3, F(79703, 100000), F(64832, 100000), 577166248),
            (5, F(91887, 100000), F(64102, 100000), 410722592)):
        certify(prime, 2, kappa)
        certify(prime, prime, lam)
        verify_exponent(prime, kappa, 1, lam, digits)
    verify_exponent(3, F(37, 50), 2, F(2, 3), 594774906)
