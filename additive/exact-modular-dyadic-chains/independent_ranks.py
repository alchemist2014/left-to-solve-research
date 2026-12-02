"""Independent search by stars-and-bars gap allocations and labeled rank walks."""
from collections import Counter
from itertools import combinations, product
from math import gcd
import json


def slacks(t,q):
    for marks in combinations(range(t+q-1),q-1):
        edges=(-1,)+marks+(t+q-1,)
        yield [r-l-1 for l,r in zip(edges,edges[1:])]


def start_sums(coins,N):
    out=[0]
    for c in coins:
        out += [(x+c)%N for x in out]
    return out


def ranks_check():
    counts=Counter()
    for k,ts in ((1,(1,3,5,7,9)),(2,(1,3,5,7)),(3,(1,3,5)),(4,(1,3))):
        Q=1<<k
        vals=[list(range(1<<v,Q,2<<v)) for v in range(k)]
        for t in ts:
            M=1<<t.bit_length()
            N=Q*M+t
            for d in slacks(t,Q):
                e=[0]
                for x in d[:-1]:
                    e.append(e[-1]+x)
                X=[M*j+e[j] for j in range(Q)]
                for s in product(*vals):
                    ranks=start_sums(s,Q)
                    actual=start_sums([X[j] for j in s],N)
                    counts['rank_label_candidates']+=1
                    if actual!=[X[j] for j in ranks]:
                        continue
                    counts['exact_labeled_slack_arrays']+=1
                    for v,j in enumerate(s):
                        coeff=Q*e[j]-t*j
                        assert abs(coeff)<=t*(1<<v) and coeff%(2<<v)==(1<<v)
                        J={r for i,r in enumerate(ranks) if not i & (1<<v)}
                        assert all((r+(2<<v))%Q in J for r in J)
                        assert all(sum(d[(a+i)%Q] for i in range(j))==e[j] for a in J)
                    for u in (1,2,7):
                        Y=[u*j+e[j] for j in range(Q)]
                        assert start_sums([Y[j] for j in s],u*Q+t)==[Y[j] for j in ranks]
                        counts['compressed_label_tests']+=1
    return counts


def radii(counts):
    for h in range(1,10):
        M=1<<h
        for t in range(1,32,2):
            if M<=t:
                continue
            for k in (0,1):
                # All single rank-tail perturbations at Q=2 come from one slack.
                Q=1<<k
                N=M*Q+t
                for e in (range(t+1) if k else (0,)):
                    A=[1<<j for j in range(h)]
                    if k:
                        A.append(M+e)
                    for lam in range(1,N//2+1):
                        if gcd(lam,N)>1:
                            continue
                        vals=[x*lam%N for x in A]
                        R=max(min(y,N-y) for y in vals)
                        if M>=2*t:
                            assert 3*R>=N
                        if M>2*t:
                            assert 12*(t+1)*R>=4*(t+1)*N+M
                        counts['codimension_zero_one_scaled_radii']+=1
    return counts


if __name__=='__main__':
    print(json.dumps(dict(sorted(radii(ranks_check()).items())),indent=2))
