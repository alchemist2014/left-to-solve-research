"""Alternative two-extension search using disjoint cyclic translates of occupied subsets."""
from itertools import combinations


def search(n):
    modulus = 2**n+10
    half = modulus//2
    limit = (1 << modulus)-1
    h = n-2
    def move(bits, distance):
        return ((bits << distance) & limit) | (bits >> (modulus-distance))

    for mask in range(2**h):
        # For an odd half-period the parity of a lifted residue singles it out.
        coins = [next(x for x in (2**j, half+2**j) if x%2 == (mask >> j) % 2)
                 for j in range(h)]
        base = 0
        for size in range(h+1):
            for subset in combinations(coins,size):
                base |= 1 << (sum(subset)%modulus)
        assert base.bit_count() == 2**h
        for a in range(1, half):
            first = move(base, a)
            if base & first:
                continue
            first |= base
            for b in range(a+1,half):
                if not first & move(first, b):
                    yield n, mask, a, b


if __name__ == "__main__":
    print("rank,mask,external_a,external_b")
    for n in (9,10):
        for row in search(n):
            print(",".join(map(str,row)))
