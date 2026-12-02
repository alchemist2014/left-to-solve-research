"""Enumerate centered exact coin systems directly, with independent sign weights."""
import json
from math import gcd


def scan(n):
    order = (1 << n) + 4
    half = order // 2
    mask = (1 << order) - 1
    terminal = []
    for number_of_increments in (1, 2):
        model = [(1 << i) + (i >= n - number_of_increments) for i in range(n)]
        terminal.append({tuple(sorted(min(u*a % order, -u*a % order) for a in model))
                         for u in range(1, order) if gcd(u, order) == 1})
    result = dict(kernel_or_one_odd=0, two_odd_model=0, three_odd_model=0, other=0)
    examples = []
    least_radius = half

    def visit(prefix, occupied, start):
        nonlocal least_radius
        remaining = n - len(prefix)
        if not remaining:
            least_radius = min(least_radius, prefix[-1])
            if half in prefix or sum(a % 2 for a in prefix) == 1:
                key = 'kernel_or_one_odd'
            elif prefix in terminal[0]:
                key = 'two_odd_model'
            elif prefix in terminal[1]:
                key = 'three_odd_model'
            else:
                key = 'other'
                if len(examples) < 2:
                    examples.append(prefix)
            result[key] += 1 << (n - (half in prefix))
            return
        for a in range(start, half + 2 - remaining):
            shifted = ((occupied << a) & mask) | (occupied >> (order - a))
            if not (occupied & shifted):
                visit(prefix + (a,), occupied | shifted, a+1)

    visit((), 1, 1)
    if n < 4:
        return dict(n=n, modulus=order, unrestricted=sum(result.values()), least_radius=least_radius)
    if n == 5:
        known = (1, 6, 11, 13, 15)
        known_orbit = {tuple(sorted(min(u*a % order, -u*a % order) for a in known))
                       for u in range(1, order) if gcd(u, order) == 1}
        assert set(examples) == known_orbit and result['other'] == 64
    h = 1 << (n - 2)
    totient = sum(gcd(i,h+1) == 1 for i in range(1, h+2))
    binary_parents = h*totient//(2*(n-2))
    expected = (6*h*h+2*h)*binary_parents + (1<<n)*totient
    assert sum(result.values()) == expected + result['other']
    assert bool(result['other']) == (n == 5)
    return dict(n=n, modulus=order, families=result, unrestricted=sum(result.values()),
                ordinary_formula=expected, other_examples=examples, least_radius=least_radius)


if __name__ == '__main__':
    print(json.dumps([scan(n) for n in range(1, 8)], indent=2))
