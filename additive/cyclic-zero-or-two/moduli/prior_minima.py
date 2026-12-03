"""Combine reported OEIS A398173 minima with the zero-or-two upper bounds."""
import json
from math import isqrt


def main():
    # A398173, terms 1 through 21, accessed 3 December 2026.
    minima = [3, 4, 5, 7, 7, 8, 9, 10, 11, 11, 12, 13, 13, 13, 14, 15,
              15, 16, 16, 16, 17]
    primes = [p for p in range(3, 80)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    assert len(primes) == len(minima) and primes[-1] == 79
    rows = []
    for p, minimum in zip(primes, minima):
        largest = max(k for k in range(2, p + 1)
                      if k * (k - 1) <= 3 * (p - 1)
                      and k * (k + 1) % 4 == 0 and k * (k + 1) <= 4 * p)
        assert (largest < minimum) == (p >= 7)
        rows.append([p, minimum, largest])
    print(json.dumps({"columns": ["prime", "reported_uncapped_minimum",
                                  "largest_size_permitted_by_energy_and_pair_count"],
                      "rows": rows}, indent=2))


if __name__ == "__main__":
    main()
