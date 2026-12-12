"""Integer cross-checks for the restricted claims in ERDOS-1100.md."""
from itertools import combinations, product


def adjacent(weights):
    sums = [0]
    for w in weights:
        sums += [x+w for x in sums]
    if len(set(sums)) != len(sums):
        return None
    order = sorted(range(len(sums)), key=sums.__getitem__)
    return sum(not (a & b) for a, b in zip(order, order[1:]))


def require(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def shifted():
    f, g = 0, 1
    counts = [1]
    for d in range(1, 11):
        f, g = g, f+g
        a = counts+[0]
        counts = [v for x, y in zip(a, a[1:]) for v in (x, x+y)]
        direct = [0]*(1 << d)
        for x in range(1 << d):
            for y in range(x, 1 << d):
                if not (x & y):
                    direct[y-x] += 1
        require(counts == direct and max(counts) == g, d)
        best = []
        for h in range((1 << d)+2):
            exact = d+1 if h >= 1 << d else sum(counts[h:h+2])+h.bit_length()
            observed = adjacent([2 << i for i in range(d)]+[2*h+1])
            require(exact == observed, d, h)
            best.append(exact)
        require(max(best) == best[(1 << d)//3] == f+g+d-1, d)
        print(f"d={d} max_B={g} exact_max={max(best)} witness_h={(1 << d)//3}")


def perturbations():
    scale = 12
    total = separated = 0
    f, g = 0, 1
    for d in range(1, 6):
        f, g = g, f+g
        for errors in product((-1, 0, 1), repeat=d):
            weights = [(scale << i)+e for i, e in enumerate(errors)]
            err = sum(map(abs, errors))
            for r in (1, 2):
                for extra in combinations((1, 5, 6, 10, 13, 18, 21, 26, 31, 52, 113), r):
                    observed = adjacent(weights+list(extra))
                    if observed is None:
                        continue
                    total += 1
                    choices = (scale + 3*err + scale-1)//scale
                    require(observed <= 3**r * choices * g + 2**r-1, weights, extra)
                    distances = [abs(sum(x*s for x, s in zip(extra, signs)))
                                 for signs in product((-1, 0, 1), repeat=r) if any(signs)]
                    if all(min(x % scale, -x % scale) > err for x in distances):
                        separated += 1
                        require(observed <= d+((3**r-1)//2)*(f+g), weights, extra)
                        if r == 1:
                            h = extra[0]//scale
                            reference = adjacent([2 << i for i in range(d)]+[2*h+1])
                            require(observed == reference, weights, extra)
    print(f"distinct-subset-sum perturbation cases={total}, separated={separated}")


if __name__ == "__main__":
    shifted()
    perturbations()
