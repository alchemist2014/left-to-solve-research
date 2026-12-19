"""Integer verification of the Fourier certificate. Python 3.10 or later."""
from fractions import Fraction
from math import comb, factorial
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def quotient(weights):
    # R(x) = sum_{j>=1} a_j (T_j(x)-1), where T_j is Chebyshev's polynomial.
    # Return the power coefficients of Q = R / (1-x), in increasing order.
    result = [-sum(weights[1:])] + [0]*(len(weights)-1)
    prev, cur = [1], [0, 1]
    for w in weights[1:]:
        for j, c in enumerate(cur):
            result[j] += c*w
        nxt = [0]+[2*c for c in cur]
        for j, c in enumerate(prev):
            nxt[j] -= c
        prev, cur = cur, nxt
    for j in range(1, len(result)):
        result[j] += result[j-1]
    require(result.pop() == 0, "R(1) is nonzero")
    return result


def bernstein(q):
    # Power basis on [-1,1] -> power basis after x=2u-1 -> Bernstein on [0,1].
    # Multiply all ordinates by d!, a common positive integer.
    d = len(q)-1
    c = [0]*(d+1)
    for i, v in enumerate(q):
        for j in range(i+1):
            c[j] += v * comb(i,j) * (-1)**(i-j) * 2**j
    scaled = [v * factorial(j) * factorial(d-j) for j,v in enumerate(c)]
    return [sum(scaled[j]*comb(i,j) for j in range(i+1)) for i in range(d+1)]


def halve(b):
    # Midpoint de Casteljau, both child vectors rescaled by 2**degree.
    lo, hi = [], []
    while b:
        lo.append(b[0] << (len(b)-1))
        hi.append(b[-1] << (len(b)-1))
        b = [x+y for x,y in zip(b, b[1:])]
    return lo, hi[::-1]


def positive(b):
    stack = [(b, 0)]
    leaves, maximum = 0, 0
    while stack:
        co, level = stack.pop()
        if min(co) > 0:
            leaves += 1
            maximum = max(maximum, level)
            continue
        require(co[0] > 0 and co[-1] > 0, "nonpositive endpoint found")
        require(level < 30, "positivity undetermined at depth limit")
        stack.extend((c, level+1) for c in halve(co))
    return leaves, maximum


if __name__ == "__main__":
    a = [int(i) for i in Path(__file__).with_name("weights.txt").read_text().split()]
    M = 96
    require(a[0] > 0 and a[0] + 2*sum(a[1:]) == 0, "normalization")
    require(min(a[M:]) >= 0, "negative exterior ordinate")
    q = quotient(a)
    u = -sum(j*j*w for j,w in enumerate(a))
    require(sum(q) == u and u > 0, "Q(1) check")
    pieces, depth = positive(bernstein(q))
    ratio = Fraction(a[0]*M**3, 4*u)
    # The lower bound pi>3.14159 follows, e.g., by the alternating Taylor
    # series in Machin's identity pi = 16 atan(1/5) - 4 atan(1/239).
    lower_pi = 16*sum(Fraction((-1)**j,(2*j+1)*5**(2*j+1)) for j in range(6)) - Fraction(4,239)
    require(lower_pi > Fraction(314159,100000), "pi lower bound")
    require(27*ratio < 4*lower_pi**2*Fraction(1267867,1000000)**3, "coefficient bound")
    print(f"M = {M}, degree = {len(q)-1}, positive pieces = {pieces}, max depth = {depth}")
    print(f"k(0) = {a[0]}, Q(1) = {u}, k(0)/C = {ratio}")
    print("All signs and the strict bound gamma < 1.267867 verified by integer arithmetic.")
