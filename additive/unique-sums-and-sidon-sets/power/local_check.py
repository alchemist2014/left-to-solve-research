"""Finite checks of the signed tests and one mixed product. Python 3.10+.

All local ordered pairs are enumerated at q=13. Grouping by the actual
integer difference counts word quadruples and sextuples for fixed rows,
including repetitions. The small product is a deterministic example,
not a check of the probabilistic method or its asymptotic parameters.
"""
from collections import Counter
from heapq import merge
from itertools import combinations, groupby, product

if not __debug__:
    raise RuntimeError("Run without Python optimization.")


def tests(m, q):
    return m if len(m) == 1 else (*m, sum(m) % q)


def signs(u, width):
    return tuple((-1) ** (u & r).bit_count() for r in range(1, 1 << width))


def encode(u, m, q):
    return sum(s * 5 ** (q*i + x)
               for i, (s, x) in enumerate(zip(signs(u, len(m)), tests(m, q), strict=True)))


def blocks(q):
    # Read a whole test block as a balanced base-5**q digit. A blank in
    # the symbol record can have either zero digits or one digit of size 2.
    lookup = {0: ()}
    for i in range(q):
        for s in (-1, 1):
            lookup[2*s*5**i] = ((i, 2*s),)
    for i, j in combinations(range(q), 2):
        for s, t in product((-1, 1), repeat=2):
            lookup[s*5**i + t*5**j] = ((i, s), (j, t))
    assert len(lookup) == 1 + 2*q*q
    return lookup


def decode(value, radix, count, lookup):
    result = []
    for _ in range(count):
        digit = (value + radix//2) % radix - radix//2
        result.append(lookup[digit])
        value = (value-digit)//radix
    assert value == 0
    return result


def recovery(family, digits, projections, row_signs):
    """Check one fiber of the integer difference map, including zero."""
    offsets = tuple(sum(s for _, s in block) for block in digits)
    visible = any(len(block) == 2 for block in digits)
    rows = set()
    partners = {}
    ordered = set()
    for u, v, m, n in family:
        assert visible == (m != n)
        assert offsets == tuple(s-t for s, t in zip(row_signs[u], row_signs[v]))
        rows.add((u, v))
        if visible:
            assert (m, n) not in ordered
            ordered.add((m, n))
        for i, block in enumerate(digits):
            x, y = projections[m][i], projections[n][i]
            if len(block) == 2:
                assert sorted((x, y)) == [slot for slot, _ in block]
            else:
                assert x == y and (not block or block[0][0] == x)
        assert partners.setdefault(m, n) == n and partners.setdefault(n, m) == m
    if any(offsets):
        assert len(rows) == 1
        if not visible:
            assert len(family) == 1
    else:
        assert all(u == v for u, v in rows)
    return visible


def add_counts(family, four, reversed_four, six):
    # Multiplicities within one difference fiber. No independence of word
    # values is imposed, except that a reversed pair must really be reversed.
    freq = Counter((u, v) for u, v, _, _ in family)
    reverse = Counter((u, v, x, y) for u, v, m, n in family
                      for x, y, p, r in family if (p, r) == (n, m))
    for a, b in product(freq, repeat=2):
        count = freq[a]*freq[b]
        four[a, b] += count
        flipped = reverse[a+b]
        for c, number in freq.items():
            six[a, b, c] += count*number
            reversed_four[a, b, c] += flipped*number


def local(width, q=13):
    words = list(product(range(q), repeat=width))
    h = len(words)
    rows = range(1 << width)
    projections = [tests(m, q) for m in words]
    row_signs = [signs(u, width) for u in rows]
    values = [encode(u, m, q) for u in rows for m in words]
    assert len(set(values)) == len(values)
    for u, v in product(rows, repeat=2):
        sums = {values[u*h+i]+values[v*h+i] for i in range(h)}
        assert len(sums) == (h if u == v else h//q)
    lookup = blocks(q)
    four, flipped = Counter(), Counter()
    six = [Counter(), Counter()]
    pairs = sorted((x-y, i, j) for i, x in enumerate(values) for j, y in enumerate(values))
    fibers = 0
    for d, group in groupby(pairs, key=lambda z: z[0]):
        family = [(i//h, j//h, i % h, j % h) for _, i, j in group]
        digits = decode(d, 5**q, (1 << width)-1, lookup)
        visible = recovery(family, digits, projections, row_signs)
        assert (d == 0) == (not any(digits))
        add_counts(family, four, flipped, six[visible])
        fibers += 1
    assert max(four.values()) == 2*h*h-h
    for (u, v), a, b in product(product(rows, repeat=2), repeat=3):
        key = (u, v), a, b
        limit = h*h+h*(q-1) if u == v else h+2**width*h*(q-1)
        assert flipped[key] <= limit
        assert six[0][key] <= (h**3 if u == v else h)
        assert six[1][key] <= (1 if u == v else 4**width)*h*h
    print(f"b={width}, q={q}: {len(pairs)} ordered pairs, {fibers} differences "
          f"including zero, {len(rows)**4} row quadruples, {len(rows)**6} row sextuples.")
    print("Maxima for four, reversed four, blank six, visible six:",
          *(max(counter.values()) for counter in (four, flipped, *six)))


def supports(rows):
    return {tuple(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
            for a, b in combinations(rows, 2)}


def greedy(rows, widths, q, size):
    # At q=3 a distinct unordered symbol pair is determined by its sum.
    # A zero entry is reserved for a blank in the record.
    assert q == 3
    words, images, records = [], [], set()
    projected = {support: set() for support in supports(rows)}
    ambient = q**sum(widths)
    for step in range(ambient):
        # A fixed permutation of the word space, since 5003 is coprime to 3.
        number = (step*5003) % ambient
        digits = iter(number//q**i % q for i in range(sum(widths)))
        m = tuple(tuple(next(digits) for _ in range(b)) for b in widths)
        saved = {s: tuple(m[i] for i in s) for s in projected}
        if any(saved[s] in projected[s] for s in saved):
            continue
        image = tuple(x for part in m for x in tests(part, q))
        new = set()
        for other in images:
            record = bytes(x+y if x != y else 0 for x, y in zip(image, other))
            if record in records:
                break
            new.add(record)
        else:
            assert len(new) == len(words)
            for s, values in projected.items():
                values.add(saved[s])
            records.update(new)
            words.append(m)
            images.append(image)
            if len(words) == size:
                return words
    raise ArithmeticError("Example did not reach its prescribed size")


def ordered_pairs(marks, sums):
    # Merge increasing rows to avoid storing the quadratic table in memory.
    def tail(i):
        base = marks[i][0] if sums else -marks[i][0]
        for j in range(i if sums else i+1, len(marks)):
            yield base+marks[j][0], i, j
    return merge(*(tail(i) for i in range(len(marks))))


def mixed():
    widths, q = (1, 1, 1, 2, 2, 2), 3
    rows = [(u & 1, u >> 1, u.bit_count() % 2, u, u, u) for u in range(4)]
    code = greedy(rows, widths, q, 360)
    for s in supports(rows):
        assert 2*sum(widths[i] for i in s) > sum(widths)
        assert len({tuple(m[i] for i in s) for m in code}) == len(code)
    marks = []
    for u, row in enumerate(rows):
        for m, word in enumerate(code):
            value, shift = 0, 0
            for local_row, part in zip(row, word, strict=True):
                value += 5**shift * encode(local_row, part, q)
                shift += q*((1 << len(part))-1)
            marks.append((value, u, m))
    marks.sort()
    n = len(marks)
    assert len({x for x, _, _ in marks}) == n
    differences = Counter()
    for d, group in groupby(ordered_pairs(marks, False), key=lambda t: t[0]):
        family = [(marks[j][1:], marks[i][1:]) for _, i, j in group]
        assert d > 0 and len(family) <= 2
        if len(family) == 2:
            ((u, m), (v, r)), ((x, p), (y, z)) = family
            assert m != r and (m, r) == (z, p)
            assert (u == v and x == y) or (u, v) == (x, y)
        differences[len(family)] += 1
    assert sum(h*c for h, c in differences.items()) == n*(n-1)//2
    sums = Counter()
    for _, group in groupby(ordered_pairs(marks, True), key=lambda t: t[0]):
        sums[sum(1 for _ in group)] += 1
    assert sum(h*c for h, c in sums.items()) == n*(n+1)//2
    total = 0
    by_row = {(u, m): x for x, u, m in marks}
    for u, v in combinations(range(len(rows)), 2):
        d = sum(x != y for x, y in zip(rows[u], rows[v]))
        bound = q**(sum(widths)-d)
        assert len({by_row[u, m]+by_row[v, m] for m in range(len(code))}) <= bound
        total += bound
    assert differences[2] and max(sums) > 2 and len(code)+2*total < n
    print(f"Mixed q={q}, {len(rows)} rows and {len(code)} words, {n} marks.")
    print(f"All {n*(n-1)//2} positive-difference pairs: {dict(sorted(differences.items()))}.")
    print(f"All {n*(n+1)//2} unordered sums including doubles, max count {max(sums)}.")
    print(f"Common-word count gives a B2[2] subset upper bound of {len(code)+2*total}.")


if __name__ == "__main__":
    local(1)
    local(2)
    mixed()
