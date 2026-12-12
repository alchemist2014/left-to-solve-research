"""Exact evaluation and exhaustive tests for the six-pair rule in REVIEW.md."""
from math import isqrt


def selected(n):
    t = isqrt(2*n)-1
    q14 = 4 if t % 2 == 0 and 2*n-t*t < 3*t-6 else 1
    root = isqrt(n)
    q28 = 8 if root*(root+1) == n else 2
    return q14, q28, 3, 5, 6, 7


def candidate(n, q):
    d = (isqrt(q*q+8*q*n-1)-q)//2
    d -= (d-q) % 2
    if q == 1:
        k = d
    else:
        k = (2*q*n-d*d-1)//q
        k -= (k-q) % 2
    s = 2*n-k
    x, y = (s-d)//2, (s+d)//2
    if not (1 <= x <= y <= n and 0 < q*s-d*d <= 2*s):
        raise ArithmeticError((n, q, x, y))
    return (x*x+y*y) % s, x, y


def maximum(n):
    """Return the maximum followed by one maximizing pair."""
    if n < 1:
        raise ValueError("positive input required")
    if n < 32:
        return max(((x*x+y*y) % (x+y), x, y)
                   for y in range(1, n+1) for x in range(1, y+1))
    return max(candidate(n, q) for q in selected(n))


def run():
    best, pairs = -1, []
    equality = []
    for n in range(1, 10001):
        for x in range(1, n+1):
            r = (x*x+n*n) % (x+n)
            if r > best:
                best, pairs = r, [(x, n)]
            elif r == best:
                pairs.append((x, n))
        value, x, y = maximum(n)
        if value != best or (x, y) not in pairs:
            raise ArithmeticError((n, best, value, x, y))
        delta = 2*n-best
        if delta**2+2 < 2*n+delta:
            raise ArithmeticError(("deficit", n))
        if delta**2+2 == 2*n+delta:
            j = len(equality)
            if n != 2*j*j+3*j+2 or pairs != [(2*j*j+j+1, n)]:
                raise ArithmeticError(("equality", n, pairs))
            equality.append(n)
    if equality != [2*j*j+3*j+2 for j in range(100) if 2*j*j+3*j+2 <= 10000]:
        raise ArithmeticError("missing equality")
    print(f"50,005,000 defining pairs through n=10,000. {len(equality)} equality indices, each unique.")
    for n in range(32, 300001):
        values = {q: candidate(n, q)[0] for q in range(1, 9)}
        if max(values.values()) != max(values[q] for q in selected(n)):
            raise ArithmeticError(("six-pair rule", n))
    print("Six against eight candidate values agree from 32 through 300,000.")
    for n in (1001, 11772, 10**12, 10**50):
        r, x, y = maximum(n)
        print(f"n={n}, maximum={r}, x={x}, y={y}, deficit={2*n-r}")


if __name__ == "__main__":
    run()
