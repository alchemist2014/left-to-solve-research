"""Exact modular test for offsets from the second odd-rank binary leader."""
import json


def spread(rank):
    value = 0
    bit = 1
    while rank:
        if rank & 1:
            value += bit
        bit *= 4
        rank >>= 1
    return 2 * value


def sparse(c):
    if c & 1:
        return False
    x = c // 2
    while x:
        x, digit = divmod(x, 4)
        if digit > 1:
            return False
    return True


def leader(a, d):
    n = 2**d + 1
    x = a
    for _ in range(2*d - 1):
        x = (2*x) % n
        if x < a:
            return False
    return True


def main():
    rows = []
    all_offsets = all_constructions = 0
    for d in range(3, 33, 2):
        h = (d-1)//2
        n = (1 << d) + 1
        b = (n-3)//6
        lo, hi = 0, b-1
        while lo < hi:
            mid = (lo+hi+1)//2
            if 576*mid*(2*mid+1)**2 < n*n and 12*mid+6 <= n:
                lo = mid
            else:
                hi = mid-1
        last = lo
        legal = [c for c in range(last+1) if leader(b-c,d)]
        theoretical = [c for c in range(last+1) if sparse(c)]
        assert legal == theoretical == [spread(r) for r in range(len(legal))]
        for r in range(1 << (h-1)):
            assert leader(b-spread(r),d), (d,r)
        rows.append(dict(d=d, max_offset=last, top_window_count=len(legal),
                         all_pattern_count=1 << (h-1), examples=legal[:12]))
        all_offsets += last + 1
        all_constructions += 1 << (h-1)
    outside = []
    for d in range(23, 1002, 2):
        n = (1 << d) + 1
        k = (d+5)//6
        c = (8*16**k+4*4**k)//3
        assert 2*k+1 <= (d-3)//2
        assert not sparse(c) and leader((n-3)//6-c,d), (d,k,c)
        if d < 36:
            outside.append([d,k,c])
    first_deviations = []
    for d in range(5,30,2):
        b = ((1 << d)-2)//6
        first = next(c for c in range(2,b,2) if not sparse(c) and leader(b-c,d))
        first_deviations.append([d,first])
    print(json.dumps(dict(all_offsets=all_offsets, all_constructions=all_constructions,
                          sharpness_ranks=490, outside_examples=outside,
                          first_deviations=first_deviations, rows=rows),indent=2))


if __name__ == "__main__":
    main()
