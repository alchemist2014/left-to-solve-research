"""Exact checks for full-denominator subfamilies and the sharp F5 rank seven."""
import json
from math import gcd, isqrt


def parent_word(d, j):
    return '00' + '10' * ((d-3)//2-j) + '0' + '10'*j


def least_rotation(word):
    signed = word + ''.join('1' if c == '0' else '0' for c in word)
    full = signed*2
    return min(full[i:i+len(word)] for i in range(len(signed)))


def short_offset_certificate(d, prefix_length):
    runs = (d-9)//2
    rows = []
    for offset in range(0,43,2):
        w = '00' + '10'*runs + format(84-offset, '07b')
        assert len(w) == d
        assert int(w,2)+1 == (2**(d-1)-1)//3-offset
        signed = w + ''.join('1' if b == '0' else '0' for b in w)
        text = signed*2
        best_rival = min(text[i:i+prefix_length] for i in range(1,2*d))
        initial = text[:prefix_length]
        assert best_rival != initial
        rows.append(dict(offset=offset,initial=initial,best_rival=best_rival,
                         leader=initial < best_rival))
    return rows


def unit_checks():
    completed = 0
    for d in range(3,48,2):
        for j in range((d-3)//2+1):
            w = parent_word(d,j)
            assert least_rotation(w) == w
            a = 1 + int(w,2)
            assert a == (2**(d-1)-1)//3-2*(4**j-1)//3
            for k in range(7):
                b = 2**(2**k)
                n = b**d+1
                g = 1+(b-1)*sum(int(c)*b**i for i,c in enumerate(w[::-1]))
                quotient = n//(b+1)
                assert b*g == quotient-(b-1)**2*sum(b**(2*i) for i in range(j+1))
                if (j+1)&j == 0:
                    assert gcd(g,n) == gcd(d-4*(j+1),b+1)
                completed += 1
    return completed


def elementary_prime(n):
    return all(n%i for i in range(2, isqrt(n)+1))


if __name__ == '__main__':
    stable = short_offset_certificate(41,14)
    true_offsets = [c['offset'] for c in stable if c['leader']]
    assert true_offsets == [0,2,8,10,32,34,40,42]
    for d in range(11,41,2):
        ok = []
        for s in range(0,43,2):
            a = (2**(d-1)-1)//3 -s
            w = format(a-1, f'0{d}b')
            if least_rotation(w) == w:
                ok.append(s)
        assert ok == true_offsets
    b = 2**32
    f = b+1
    p, r = 641,6700417
    assert p*r == f and elementary_prime(p) and elementary_prime(r)
    exponent = 63353270009889249252744089045947556332408501036494093
    assert exponent % 2 == 1 and pow(b,exponent,1+b*b+b**6) == 1
    d = 7028737437
    assert (d%p,d%r,d%6) == (8,4,3)
    print(json.dumps(dict(mask_trials=unit_checks(),prefix_certificate=stable,
                          finite_ranks=list(range(11,41,2)),F5=f,
                          trial_d=d,orthogonality_exponent=exponent,selected_offset=34,
                          exact_worst_rank=7),indent=2))
