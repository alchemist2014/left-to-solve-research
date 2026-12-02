"""Exact replay with Python 3.10+. No external packages."""
import json
from itertools import combinations
from math import gcd

def digit_step(carry, digit):
    x, y = carry
    output = (x + y + digit) % 2
    return (y - x - digit + output) // 2, (-x - digit + output - y) // 2

def carry_checks():
    states = {(x, y) for x in range(-2, 3) for y in range(-2, 3) if x*x+y*y <= 5}
    assert all(digit_step(c, d) in states for c in states for d in (0, 1))
    image = states
    zeros = [len(image)]
    for _ in range(8):
        image = {digit_step(c, 0) for c in image}
        zeros.append(len(image))
    assert image == {(0, 0)}
    image = states - {(0, 0)}
    transient = [len(image)]
    for _ in range(5):
        image = {digit_step(c, d) for c in image for d in (0, 1)} - {(0, 0)}
        transient.append(len(image))
    classes = [{(1, 0), (-1, 0)}, {(0, 1), (0, -1)}, {(1, 1), (-1, -1)}]
    assert image == set.union(*classes)
    matrix = []
    for group in classes:
        rows = {tuple(sum(digit_step(c, d) in target for d in (0, 1)) for target in classes) for c in group}
        assert len(rows) == 1
        matrix.append(list(rows.pop()))
    assert matrix == [[0,0,1],[1,1,0],[0,2,0]]
    return dict(all_zero_images=zeros, nonzero_images=transient, transition_matrix=matrix)

def centered(x, modulus):
    r = x % modulus
    return min(r, modulus-r)

def gaussian(n):
    g = (-4)**(n//4)
    modulus = 2**n + 1
    multiplier, remainder = divmod(3*g*g-2*g+4, 10)
    assert remainder == 0 and gcd(multiplier, modulus) == 1
    coins = [centered(multiplier*pow(g-1, j, modulus), modulus) for j in range(n)]
    assert min(coins) > 0 and len(set(coins)) == n
    assert 10*max(coins) == 3*modulus + max(1-2*g, 1+3*g)
    bits = 1
    mask = (1 << modulus) - 1
    for a in coins:
        bits |= ((bits << a) & mask) | (bits >> (modulus-a))
    count = bits.bit_count()
    if n <= 16:
        points = {(0, 0)}
        x, y = 1, 0
        for _ in range(n):
            points |= {(p+x, q+y) for p, q in points}
            x, y = -x-y, x-y
        assert len(points) == 2**n
        assert len({(p+g*q) % modulus for p,q in points}) == count
    return dict(n=n, modulus=modulus, largest_coin=max(coins), distinct_sums=count,
                shortfall_from_two_to_n=2**n-count)

def shift_three(n):
    modulus = 2**n + 3
    radii = {}
    for a in range(1, modulus//2+1):
        if gcd(a, modulus) == 1:
            radii[a] = max(centered(a << j, modulus) for j in range(n))
    optimum = min(radii.values())
    minimizers = sorted(a for a, r in radii.items() if r == optimum)
    first = (2**(n-1) + 1)//3 if n%2 == 0 else (2**(n-2) + 1)//3
    assert minimizers == ([first] if n%2 == 0 else [first, 2*first])
    assert optimum == 3*2**(n-3)+1
    return dict(n=n, unit_sign_classes=len(radii), optimum=optimum, minimizers=minimizers)

def unrestricted_small(n):
    modulus = 2**n+3
    best, checked = modulus, 0
    for coins in combinations(range(1,modulus//2+1), n):
        checked += 1
        support = {0}
        for a in coins:
            support |= {(x+a) % modulus for x in support}
        if len(support) == 2**n:
            best = min(best, max(coins))
    assert best == 3*2**(n-3)+1
    return dict(n=n, signed_normalized_sets=checked, minimum=best)

if __name__ == '__main__':
    report = dict(carries=carry_checks(), gaussian=[gaussian(n) for n in range(8,29,4)],
                  shift_three=[shift_three(n) for n in range(3,18)],
                  direct_shift_three=[unrestricted_small(n) for n in range(3,6)])
    print(json.dumps(report, indent=2))
