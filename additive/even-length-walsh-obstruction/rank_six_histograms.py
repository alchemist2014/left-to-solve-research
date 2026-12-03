"""Exact necessary lower-Walsh histograms for uniform pair sums on (Z/4)^6."""
import json


def enumerate_histograms(values, slots=64, total=0, squares=4032):
    if len(values) == 1:
        v = values[0]
        if slots*v == total and slots*v*v == squares:
            yield (slots,)
        return
    v,*rest = values
    for count in range(slots+1):
        size, s, ss = slots-count, total-count*v, squares-count*v*v
        if ss < 0 or ss*size < s*s or s < size*rest[0] or s > size*rest[-1]:
            continue
        for tail in enumerate_histograms(rest,size,s,ss):
            yield (count,)+tail


def audit_residue(t):
    # Actual B has one fixed residue. Exact pointwise E*E bound: B >= -7.
    values = [x for x in range(-7,64,2) if x%16 == t]
    rows=[]
    for counts in enumerate_histograms(values):
        negative = sum(k*max(0,-16-4*v) for v,k in zip(values,counts))
        allowed = negative <= 120
        why = '' if allowed else 'negative convolution exceeds 120'
        if allowed and t == 13:
            # h=(B+3)/16 has off-origin autocorrelation two.
            entries = [((b+3)//16,k) for b,k in zip(values,counts) if k]
            mass = sum(x*k for x,k in entries)
            squared = sum(x*x*k for x,k in entries)
            support = sum(k for x,k in entries if x)
            largest = max(x for x,k in entries)
            assert (mass,squared)==(12,18)
            if largest > 1 and support > 1:
                why = 'a duplicated label and a second support point exceed autocorrelation two'
                allowed = False
        rows.append(dict(counts={b:k for b,k in zip(values,counts) if k}, negative=negative,
                         passes=allowed, reason=why))
    return dict(residue=t, histograms=rows)


if __name__=='__main__':
    data = [audit_residue(t) for t in range(1,16,2)]
    surviving = sorted(x['residue'] for x in data if any(v['passes'] for v in x['histograms']))
    assert surviving == [15]
    feasible_odd_parts = [m for m in range(1,16,2) if any((m*b)%16 in (1,15) for b in surviving)]
    assert feasible_odd_parts == [1,15]
    print(json.dumps(dict(surviving_actual_Walsh_residues=surviving,
                          feasible_odd_parts_mod16=feasible_odd_parts, classes=data), indent=2))
