"""Normalized direct test of every prefix marker at every candidate price."""

from fractions import Fraction as F


def parameters(n):
    """Coefficient, marker scale and tolerance for the dyadic block n."""
    length = n.bit_length()
    scale = 1 + F(length - 1, 256)
    rho = 1 + F(length.bit_length() - 1, 256)
    cube = 1
    while cube**3 < n:
        cube += 1
    return cube * scale**4, 1 / (2 * scale**4 * rho), 1 / (16 * rho)


def cutoff(n, h, prices, live, block):
    """Return the cheapest passing price and its ordinary travel cutoff."""
    coefficient, b, mu = parameters(n)
    spacing_squared = coefficient / n

    def moment(price):
        return 1 + sum(max(0, price - m) ** 2 for _, m, _ in block) / coefficient

    limits = []
    for position, _, label in block:
        previous = [prices[i] for i in live if i < position]
        if previous:
            r = min(previous)
            limits.append((position, label, r, moment(r)))

    def passes(i):
        for position, label, r, x in limits:
            if position >= i:
                continue
            # Compare U^2/b^2 with the smaller squared threshold. With
            # a nonpositive discount the second threshold is infinite.
            threshold = 1 / x**2
            if prices[i] < r:
                second = spacing_squared / (x * (r - prices[i]) ** 2)
                threshold = min(threshold, second)
            if (label / b) ** 2 <= threshold:
                return False
        return True

    q = min(prices[i] for i in live if passes(i))
    return q, q + mu * (spacing_squared * moment(q) + (q - h) ** 2)
