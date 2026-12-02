"""Enumerate odd-base cyclotomic orbits and compare the four explicit formulas."""
from collections import deque
from math import prod
import json


def predicted(q, m):
    modulus = q**m + 1
    h = m & -m
    k = h.bit_length() - 1
    d = m // h

    def product(j):
        return prod(q ** (1 << i) - 1 for i in range(j))

    first = modulus // 2
    second = (q - 1) * product(k) * (modulus // (q**h + 1)) // 2
    if m == 2:
        leaders = [first, second, second - 1, second - (q - 1)]
    elif m == 4:
        third = second - (q - 1)
        leaders = [first, second, third, third - 1]
    elif d == 1:
        third = second - (q - 1) * product(k - 2)
        fourth = second - (q - 1) * q ** (h // 4) * product(k - 3)
        leaders = [first, second, third, fourth]
    else:
        numerator = (q - 1) * product(k) * (q ** (m - h) + q**h)
        gap, remainder = divmod(numerator, q**h * (q**h + 1))
        assert remainder == 0
        third = second - gap
        gap = ((q - 1) * product(k + 1) if d >= 5
               else (q - 1) * q ** (h // 2) * product(k))
        leaders = [first, second, third, third - gap]
    return [a for a in leaders if a > 0]


def orbit_scan(q, m):
    modulus = q**m + 1
    seen = bytearray(modulus)
    top = deque(maxlen=4)
    for a in range(1, modulus):
        if seen[a]:
            continue
        top.appendleft(a)
        b = a
        while not seen[b]:
            seen[b] = 1
            b = b * q % modulus
    return list(top)


def centered_digits(a, q, m):
    x = a - 1
    digits = []
    for _ in range(m):
        x, digit = divmod(x, q)
        digits.append(digit - q // 2)
    return digits[::-1]


def main():
    scans = []
    for q in (3, 5, 7, 9, 11, 13, 15, 17):
        m = 2
        while q**m <= 2_000_000:
            leaders = orbit_scan(q, m)
            assert leaders == predicted(q, m), (q, m, leaders)
            scans.append(dict(q=q, m=m, leaders=leaders))
            m += 2
    seeds = {}
    for q, m in ((3, 4), (3, 2), (5, 2)):
        seeds[f"{q},{m}"] = [centered_digits(a, q, m) for a in orbit_scan(q, m)]
    assert seeds["3,4"] == [[0, 0, 0, 0], [-1, 0, 1, -1], [-1, 0, 0, 0], [-1, 0, 0, -1]]
    assert seeds["3,2"] == [[0, 0], [-1, 0], [-1, -1]]
    assert seeds["5,2"][-1] == [-2, 1]
    witnesses = []
    for m in (12, 24, 48, 96):
        q = 3
        modulus = q**m + 1
        leaders = predicted(q, m)
        old_candidate = leaders[2] - q * (q - 1)**2
        smaller, exponent = min((old_candidate * pow(q, j, modulus) % modulus, j)
                                for j in range(2 * m))
        assert smaller < old_candidate
        assert all(min(a * pow(q, j, modulus) % modulus for j in range(2 * m)) == a
                   for a in leaders)
        witnesses.append(dict(q=q, m=m, old_candidate=old_candidate,
                              smaller=smaller, exponent=exponent, fourth=leaders[3]))
    print(json.dumps(dict(scans=scans, seeds=seeds, nonleaders=witnesses), indent=2))


if __name__ == "__main__":
    main()
