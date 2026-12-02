"""Check every binary profile on equal-width grids through eleven cells."""
from itertools import product
import json


def passes(count, shift):
    # (sqrt(2) - 1) * crossing <= shift, in units of one cell.
    if count <= shift:
        return True
    return (count-shift)**2 <= 2*shift**2


def audit():
    total = admitted = checks = 0
    for size in range(1, 12):
        for profile in product((0, 1), repeat=size):
            total += 1
            transitions = sum(x != y for x, y in zip(profile, profile[1:]))
            valid = True
            for shift in range(1, size+1):
                crossing = sum(profile[i] != profile[i+shift] for i in range(size-shift))
                valid &= passes(crossing, shift)
                checks += 1
            # Each density is affine between the knots evaluated above.
            assert valid == (transitions <= 2)
            admitted += valid
    return dict(max_grid_cells=11, binary_profiles=total,
                admissible_profiles=admitted, shift_tests=checks)


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
