"""Check both digit constructions and their rational gain on finite instances."""
from fractions import Fraction


def greedy_member(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


for k in range(8):
    d = 3**k
    low = [b for b in range(1, d+1) if greedy_member(b-1)]
    standard = {x for x in range(1, 9*d+1) if greedy_member(x-1)}
    alt = {d*(a-1)+b for a in (1,2,4,8,9) for b in low}
    assert standard == {d*(a-1)+b for a in (1,2,4,5) for b in low}
    assert len(alt) == 5 * 2**k and max(alt) <= 9*d
    for x in alt:
        assert all(2*y-x not in alt for y in alt if y > x)
    gain = (sum(Fraction(1,x) for x in alt-standard)
            - sum(Fraction(1,x) for x in standard-alt))
    assert gain >= Fraction(2,3)**k / 56
print('Eight complete lifts checked through horizon 19683.')
