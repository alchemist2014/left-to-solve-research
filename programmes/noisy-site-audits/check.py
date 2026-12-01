"""Compare the closed forms with exhaustive OR designs and optimal decisions."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb


def channel_weights(t, q):
    return [q.numerator**k * (q.denominator-q.numerator)**(t-k) for k in range(t+1)]


def formula(n, t, p, q):
    # Common mass denominators cancel in both comparisons.
    good = p.denominator - p.numerator
    empty = good**n
    single = p.numerator * good**(n-1)
    likelihood = channel_weights(t, q)
    peak = likelihood[0]
    total = sum(comb(t, k) * max(empty*l, single*peak)
                for k, l in enumerate(likelihood))
    active = sum(comb(t, k) for k, l in enumerate(likelihood) if k and single*peak >= empty*l)
    return total, active*peak


def outcomes(columns):
    """Enumerate every underlying site vector, retaining its size and its OR."""
    signal = [0]
    for c in columns:
        signal.extend([old | c for old in signal])
    return [(s.bit_count(), y) for s, y in enumerate(signal)]


def optimal_decoder(states, n, t, p, q):
    """Exhaust all decoded vectors at each received word, including tied optima."""
    prior = [p.numerator**k * (p.denominator-p.numerator)**(n-k) for k in range(n+1)]
    law = channel_weights(t, q)
    total = singles = 0
    for received in range(1 << t):
        best = (-1, -1)
        for k, code in states:
            likelihood = law[(received ^ code).bit_count()]
            # Lexicographic objective: maximize full recovery, then singleton recovery.
            score = (prior[k]*likelihood, likelihood if k == 1 else 0)
            if score > best:
                best = score
        total += best[0]
        singles += best[1]
    return total, singles


def exhaustive(n, t, parameters):
    best = {pair: (-1, -1) for pair in parameters}
    count = 0
    for cols in combinations_with_replacement(range(1 << t), n):
        states = outcomes(cols)
        for p, q in parameters:
            best[p, q] = max(best[p, q], optimal_decoder(states, n, t, p, q))
        count += 1
    for (p, q), score in best.items():
        assert score == formula(n, t, p, q), (n, t, p, q, score)
    return count


def main():
    grid = [(Fraction(p), Fraction(q))
            for p in ('1/20', '1/5', '1/4', '2/5')
            for q in ('0', '1/10', '1/5', '1/4')]
    count = comparisons = 0
    for n, t, pairs in [(2, 1, grid), (3, 2, grid), (4, 2, grid), (5, 2, grid),
                        (7, 3, [(Fraction(1, 5), Fraction(1, 10))])]:
        tested = exhaustive(n, t, pairs)
        count += tested
        comparisons += tested*len(pairs)
        print(f"n={n}, t={t}: {tested} designs up to site permutation, {len(pairs)} noise/prior pairs")
    print(f"{count:,} designs; {comparisons:,} design/parameter combinations")
    p, q = Fraction(1, 20), Fraction(1, 10)
    for n, t in [(18, i) for i in range(5)] + [(180, 7)]:
        total, single = formula(n, t, p, q)
        success = Fraction(total, p.denominator**n * q.denominator**t)
        worst = Fraction(single, n * q.denominator**t)
        multiple = 1 - (1-p)**n - n*p*(1-p)**(n-1)
        print(f"n={n}, t={t}: full={float(success):.10f}, worst singleton={float(worst):.10f}, "
              f"two or more={float(multiple):.10f}")


if __name__ == '__main__':
    main()
