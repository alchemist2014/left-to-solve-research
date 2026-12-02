"""Test dimension transfer by constructing defining sets from their exponents."""
import json
from functools import cache


@cache
def dimensions(q, rank):
    modulus = q**rank + 1
    seen = bytearray(modulus)
    dimension = modulus
    at_jump = {}
    for start in range(1, modulus):
        if seen[start]:
            continue
        point = start
        before = dimension
        while not seen[point]:
            seen[point] = 1
            dimension -= 1
            point = q * point % modulus
        at_jump[start] = (before, dimension)
    assert dimension == 1
    return at_jump


def image(words, q):
    if q % 2:
        previous = 1
        digits = []
        for bit in words:
            digits.append(q // 2 + bit - previous)
            previous = bit
    else:
        digits = [q // 2 - 1 + bit for bit in words]
    value = 0
    for digit in digits:
        value = q * value + digit
    return value + 1


def threshold(q, d, s, a):
    word = [int(x) for x in format(a - 1, f"0{d}b")]
    for _ in range(s):
        doubled = [b for x in word for b in (x, 1-x)]
        word = [0] + doubled[:-1]
    return image(word, q)


def main():
    rows = []
    pairs = residues = 0
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 13):
        m = 1
        while q**m <= 1_100_000:
            residues += q**m
            target = dimensions(q, m)
            levels = []
            for s in range((m & -m).bit_length()):
                d = m >> s
                source = dimensions(2, d)
                if q == 2 and s == 0:
                    # Identity map, excluded from the number of nontrivial tests.
                    continue
                for a, source_pair in source.items():
                    delta = threshold(q, d, s, a)
                    observed = target[delta]
                    expected = tuple(1 + q % 2 + (1 << s) * (k - 1) for k in source_pair)
                    assert observed == expected, (q, m, d, s, a, delta, observed, expected)
                initial = threshold(q, d, s, 1)
                before, after = target[initial]
                assert before == 1 + q % 2 + (1 << (d + s))
                assert before - after == 2 * m
                if q == 2 and s == 1:
                    assert initial == ((1 << m) + 2) // 6
                levels.append(dict(s=s, d=d, leaders=len(source), threshold=initial, dimension=before))
                pairs += len(source)
            if levels:
                rows.append(dict(q=q, m=m, levels=levels))
            m += 1
    print(json.dumps(dict(named_fields=[2,3,4,5,7,8,9,11,13], nontrivial_thresholds=pairs,
                          nonzero_residues=residues, rows=rows), indent=2))


if __name__ == "__main__":
    main()
