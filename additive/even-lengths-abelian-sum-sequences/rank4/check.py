"""Exact explicit length-4096 profile on (Z/4Z)^4 and its odd dilations."""
from collections import Counter
from itertools import product
import json


# Row J ranges from 1 through 15. Bit z in a mask encodes low-bit vector z.
# First mask gives all four positions, second mask gives its negative signs.
ROWS = [
    (17476, 16384), (13056, 12800), (34833, 34832), (2570, 2568),
    (8481, 256), (17025, 16897), (26880, 18432), (240, 16),
    (33345, 577), (49155, 16384), (16920, 24), (20485, 16384),
    (16932, 36), (5250, 130), (1545, 1545),
]
GROUP = list(product(range(4), repeat=4))


def sign(mask):
    return -1 if mask.bit_count() % 2 else 1


def profile(r):
    if r <= 0 or r % 8:
        raise ValueError("expected a positive multiple of eight")
    f = {}
    for x in GROUP:
        z = sum((xi % 2) << i for i, xi in enumerate(x))
        u = sum((xi // 2) << i for i, xi in enumerate(x))
        low = 15 if z == 0 else -1
        if r % 16 == 0:
            high = (256 if not any(x) else 0) - (16 if z == 0 else 0)
        else:
            c = sum((-1 if (neg >> z) & 1 else 1) * sign(j & u)
                    for j, (pos, neg) in enumerate(ROWS, 1) if (pos >> z) & 1)
            eta = 1 if (r // 8) % 4 == 1 else -1
            high = 8 * eta * c
        mass, rem = divmod(r**4 + r*r*low + r*high, 256)
        assert rem == 0 and mass >= 0
        f[x] = mass
    assert sum(f.values()) == r**4
    return f


def pair_counts(f):
    counts = Counter()
    for i, x in enumerate(GROUP):
        for j in range(i, len(GROUP)):
            y = GROUP[j]
            s = tuple((a+b) % 4 for a, b in zip(x, y))
            count = f[x]*f[y] if i != j else f[x]*(f[x]-1)//2
            counts[s] += count
    return counts


def verify_fourier(f):
    histogram = Counter()
    for a in GROUP:
        re = im = 0
        for x, mass in f.items():
            j = sum(v*w for v, w in zip(a, x)) % 4
            re += mass*(1,0,-1,0)[j]
            im += mass*(0,1,0,-1)[j]
        assert im == 0
        if not any(a):
            assert re == 4096
        elif not any(v % 2 for v in a):
            assert re == 64
        else:
            assert abs(re) == 8
        histogram[re] += 1
    return dict(sorted(histogram.items()))


def main():
    for j, (pos, neg) in enumerate(ROWS, 1):
        places = [z for z in range(16) if (pos >> z) & 1]
        assert len(places) == 4 and neg & ~pos == 0
        a, b, c, d = places
        assert a ^ b ^ c ^ d == 0 and all(sign(j & z) == 1 for z in places)
    data = []
    for r in (8,16,24,32,40,48,56,64):
        f = profile(r)
        k = r**4
        counts = pair_counts(f)
        value, rem = divmod(k*(k-1), 512)
        assert rem == 0 and len(counts) == 256 and set(counts.values()) == {value}
        row = dict(r=r, mass=k, uniform_pair_count=value, checked_residues=len(counts))
        if r == 8:
            row["multiplicity_histogram"] = dict(sorted(Counter(f.values()).items()))
            row["fourier_histogram"] = verify_fourier(f)
        data.append(row)
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
