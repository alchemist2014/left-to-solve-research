"""Test a candidate formula for the first exception to the Moser–de Bruijn offsets."""
from pathlib import Path
from runpy import run_path
import json

orbit_count = run_path(str(Path(__file__).with_name("automaton.py")))["orbit_count"]


def first_candidate(d):
    k, residue = divmod(d, 6)
    if residue == 3:
        return 2 * 4**(k-1) * (4**(k+1) - 2)
    zeros = k if residue == 5 else k-1
    return 2 * 4**zeros * (2 + 4 * ((4**k-1)//3))


def sparse_count(offset):
    t = offset//2
    digits = []
    while t:
        t, digit = divmod(t,4)
        digits.append(digit)
    result = 0
    for j in reversed(range(len(digits))):
        if digits[j] == 1:
            result += 1 << j
        elif digits[j] >= 2:
            return result + (2 << j)
    return result+1


def main():
    rows = []
    for d in range(5, 92, 2):
        n = 2**d + 1
        b = (n-3)//6
        guess = first_candidate(d)
        counts = []
        for offset in (guess-1, guess):
            threshold = b-offset
            all_above = orbit_count(2, d, [(0,threshold-1)])
            counts.append(all_above - 1 - sparse_count(offset))
        assert counts == [0, 1], (d, counts)
        rows.append([d,guess,*counts])
    print(json.dumps(dict(columns=["rank","candidate","earlier_exceptions","exceptions_through_candidate"],
                          rows=rows), indent=2))


if __name__ == "__main__":
    main()
