"""Check the sharp threshold examples using actual exact cyclic coin lists."""
import json
from math import gcd


def example(r, slack):
    h = 2*r-1
    U = 1 << (r-1)
    W = 1 << h
    M = 2*W+slack
    N = 2*M
    assert slack % 2 == 1 and 0 < slack < U
    gaps = [U, W-U, U, W-U+slack]
    assert sum(gaps) == M
    assert min(gaps[i]+gaps[i-1] for i in range(4)) >= W
    assert all(d>0 for d in gaps)
    sheet = lambda x: int(bool(x & U))
    for d in set(gaps):
        assert all(sheet(x+d) != sheet(x) for x in range(W-d))
    assert all(any(sheet(1<<j) for j in range(i,i+r)) for i in range(h-r+1))
    # Lift each binary power to the parity prescribed by the coefficient at that bit.
    block = [x+M*((x%2)^sheet(x)) for x in (1<<j for j in range(h))]
    coins = block + [U,W]
    assert sum(x%2 for x in coins)==1 and M not in coins
    assert all(gcd(x,M)==1 for x in block)
    assert len({min(x%M, -x%M) for x in block})==h
    occupied = 1
    for a in coins:
        translated = ((occupied<<a)&((1<<N)-1)) | (occupied>>(N-a))
        assert not (translated & occupied)
        occupied |= translated
    assert occupied.bit_count() == (1 << (h+2))
    return occupied.bit_count()


if __name__ == '__main__':
    result = []
    for r in range(2,9):
        values = [example(r, s) for s in range(1, 2**(r-1), 2)]
        result.append(dict(r=r,h=2*r-1,odd_slacks=len(values),total_subset_sums=sum(values)))
    print(json.dumps(result,indent=2))
