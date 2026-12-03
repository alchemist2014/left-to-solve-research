"""Check externally supplied integer multiplicities without using their construction."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys


def check(path):
    data = Path(path).read_bytes()
    payload = json.loads(data)
    values = payload if isinstance(payload, list) else payload['multiplicities_lex']
    assert len(values) == 256 and all(type(x) is int and x >= 0 for x in values)
    positions = list(product(range(4), repeat=4))
    f = dict(zip(positions, values))
    sum_counts = []
    spectrum = Counter()
    for z in positions:
        ordered = sum(f[x]*f[tuple((t-a)%4 for t,a in zip(z,x))] for x in positions)
        diagonal = sum(f[x] for x in positions if all((2*a)%4 == t for t,a in zip(z,x)))
        sum_counts.append((ordered-diagonal)//2)
        assert (ordered-diagonal)%2 == 0
        vals = [0]*4
        for x in positions:
            vals[sum(a*t for a,t in zip(x,z))%4] += f[x]
        re, im = vals[0]-vals[2], vals[1]-vals[3]
        assert im == 0
        if any(t%2 for t in z):
            assert abs(re) == 8
        elif any(z):
            assert re == 64
        else:
            assert re == 4096
        spectrum[re] += 1
    assert set(sum_counts) == {32760}
    return dict(source=Path(path).name, sha256=sha256(data).hexdigest(), mass=sum(values),
                minimum=min(values), maximum=max(values), frequency=dict(sorted(spectrum.items())),
                strict_count=32760, residues=len(positions))


if __name__ == '__main__':
    print(json.dumps([check(p) for p in sys.argv[1:]], indent=2))
