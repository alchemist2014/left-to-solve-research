"""Check the finite necessary inequalities for 3 <= b < 1600."""
from math import comb
import json


def candidates():
    kept = []
    count = 0
    for b in range(3, 1600):
        for k in range(2, b + 1):
            if (b + k) % 2 == 0:
                continue
            g = (b + k - 1) // 2
            for m in range(2, min(b, 4 * (b - 1).bit_length())):
                count += 1
                f0 = 2 * (g + m)
                a0 = f0 - b
                limit = min(b, k + m)
                den = b*b - f0*(b - k)
                if den > 0:
                    limit = min(limit, f0*k // den)
                if limit <= m:
                    continue
                if m >= 4:
                    # Add a formal second endpoint to a singleton.
                    if limit * a0**m < f0**m:
                        continue
                    # Spreading the a0 complementary marks maximizes choices.
                    singles = min(a0, f0 - a0)
                    doubles = (a0 - singles) // 2
                    ways = sum(comb(singles, m-j) * comb(doubles, j) * 2**j
                               for j in range(min(doubles, m) + 1))
                    if limit == b and comb(k, 2) > b:
                        limit -= 1
                    if limit > m and limit * ways >= 2**m * comb(f0 // 2, m):
                        kept.append((m, -1, b, k, limit))
                    continue
                for delta in (0, 1):
                    f = f0 - delta
                    a = f - b
                    c = a - k
                    upper = min(limit, k + m - delta)
                    # Lower bounds for a single point's block degree.
                    h = 1
                    for j in range(m - 1, 0, -1):
                        h = (h*(f-2*j) + a-j-1) // (a-j)
                    deg = max((a-1+c-1) // c, h)
                    lower = max(m + 1, (f*deg + a-1) // a)
                    for rows in range(lower, upper + 1):
                        # Lower bound on total intersections of U rows.
                        q, rem = divmod(rows*b, f)
                        cost = (f-rem)*q*(q-1) + rem*q*(q+1)
                        if cost <= (b-k)*rows*(rows-1):
                            kept.append((m, delta, b, k, rows))
    return dict(count=count, kept=sorted(kept))


if __name__ == '__main__':
    print(json.dumps(candidates(), indent=2))
