"""Direct finite tests for signed exceptional displacements outside affine digit supports."""
from collections import Counter
from itertools import combinations_with_replacement
import json

def run():
    families = checks = 0
    # Finite test universes allow all admissible small ordinary partners plus
    # all translated marks used as probes. The proof covers unbounded partners.
    for k in (1, 2, 3):
        for q in (1, 2, 3, 5):
            for b in (-5, 0, 6):
                ordinary = {b+q*n for n in range(2048) if n.bit_count() <= k}
                candidates = range(b-q*(2**(k+1)), b+q*(2**(k+1))+1)
                extra = {a for a in candidates if (a-b)%q or (a-b)//q<0 or
                         ((a-b)//q).bit_count()>k}
                big = [b+q*((2**k-1) << ell) for ell in (10, 11, 12)]
                marks = sorted(ordinary | extra | set(big))
                counts = Counter(a+c for a,c in combinations_with_replacement(marks, 2))
                for a in extra:
                    for c in big:
                        assert counts[a+c] == 1
                        checks += 1
                families += 1
    return {'affine_families':families,'exceptional_unique_sums_checked':checks}
if __name__ == '__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
