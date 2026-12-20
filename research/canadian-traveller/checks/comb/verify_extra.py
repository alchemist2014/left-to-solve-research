"""Exact one-extra-arm extension. Python 3.11+, with assertions enabled."""
from fractions import Fraction as F
from math import lcm
import json

if not __debug__:
    raise RuntimeError('Enable assertions to run the checks.')

if __package__:
    from .verify_comb import components, log_bounds, physical, lower_bound, upper_bound
else:
    from verify_comb import components, log_bounds, physical, lower_bound, upper_bound


p, q, r, z, h, beta = map(F, ['1.1057', '1.816', '1.0404', '2.1156', '1.279315', '0.145921'])
alpha = beta*(z-2*r)/r


def construction(n, k):
    """Uniform subdivisions of [1,p] and [p,q]."""
    assert 1 <= k < n
    x = [1 + j*(p-1)/k for j in range(k+1)] + [p+j*(q-p)/(n-k) for j in range(1, n-k+1)]
    c = [0] + [(b-a)/(1+b) for a, b in zip(x, x[1:])]
    A = (sum(c[:k+1]) + alpha) / (1 - sum(c[k+1:]))
    a = c[:k+1] + [A*v for v in c[k+1:]]
    b = [r*v/d if d > h else F(0) for v, d in zip(a, x)]
    B = sum(b)
    T = sum(v*(1+d) for v, d in zip(b, x))
    S = p-1 + A*(q-p)
    assert sum(a) + alpha == A and 0 <= B <= A < F(1, 2)
    assert A*(z-q) > alpha*(1+z)
    nu = (1-A-B)/(2*r+1)
    mu = r*nu
    assert mu > beta
    arms = {f'v{i}': d for i, d in enumerate(x)}
    arms.update(d=r, e=r, w=z)
    edges = {f'f{i}': (f'v{i-1}', f'v{i}') for i in range(1, n+1)}
    edges.update(D=('d', 'y'), E=('e', 'y'), Y=('y', 't'), X=('w', 't'), f=(f'v{n}', 'w'))
    prior = {('X', 'D'): mu-beta, ('X', 'E'): mu-beta, ('D', 'E'): nu,
             ('f', 'D'): beta, ('f', 'E'): beta, ('f', 'Y'): alpha}
    for i in range(1, n+1):
        prior[f'f{i}', 'Y'] = a[i]
        if b[i]:
            prior[f'f{i}', 'X'] = b[i]
    assert sum(prior.values()) == 1 and min(prior.values()) > 0
    I = S - A + r*B + (1-A-B)*(2*r*r+1)/(2*r+1) + alpha*(1+z)
    L = 1 + 2*r + S - 2*r*A + 2*T - (1+r)*B + alpha*(1+z+2*r)
    R = 1 + 2*r + A*(q-1) - (1+r)*B + alpha*(1+z)
    Z = z + T + (r-1)*B + 2*(mu-beta)*(1+2*r)
    predicted = {'v0': L, 'd': R, 'e': R, 'w': Z}
    for j in range(1, n+1):
        increase = x[j]-x[j-1] - (1+x[j])*(a[j]+b[j])
        assert increase >= 0
        predicted[f'v{j}'] = predicted[f'v{j-1}'] + increase
    return arms, edges, prior, I, predicted


def check(n, k, small=False):
    arms, edges, prior, I, predicted = construction(n, k)
    informed, first, tests = components(arms, edges, prior)
    assert informed == I and predicted == first
    scale = lcm(*(x.denominator for x in arms.values())) * 1000
    lower = min(first.values())/(I + F(n+2, scale))
    report = dict(n=n, k=k, vertices=len(edges)+2, edges=len(edges)+len(arms), worlds=len(prior),
                  first=len(arms), second=tests, ratio_lower=lower_bound(lower), scale=scale)
    if small:
        dn = lcm(*(w.denominator for w in prior.values()))
        masses = {w: int(m*dn) for w, m in prior.items()}
        prices = {u: int(v*scale) for u, v in arms.items()}
        free = physical(prices, edges, masses)
        positive = physical(prices, edges, masses, step=1)
        assert free['online'] == min(first.values()) * dn * scale
        assert free['informed'] == I * dn * scale
        assert F(positive['online'], positive['informed']) >= lower
        report['posteriors'] = free['posteriors']
    return report


def limit():
    c0, c1 = log_bounds((1+p)/2)
    q0, q1 = log_bounds((1+q)/(1+p))
    b0, b1 = log_bounds(q*(1+h)/(h*(1+q)))
    t0, _ = log_bounds(q/h)
    assert q1 < 1
    A0, A1 = (c0+alpha)/(1-q0), (c1+alpha)/(1-q1)
    B0, B1 = A0*r*b0, A1*r*b1
    S0, S1 = p-1+A0*(q-p), p-1+A1*(q-p)
    mu0 = r*(1-A1-B1)/(2*r+1)
    assert F('0.079') < A0 < A1 < F('0.08')
    assert A0*(z-q) - alpha*(1+z) > F('0.008')
    assert mu0 > F('0.3') > beta
    I1 = S1-A0+r*B1+(1-A0-B0)*(2*r*r+1)/(2*r+1)+alpha*(1+z)
    L0 = 1+2*r+S0-2*r*A1+2*A0*r*t0-(1+r)*B1+alpha*(1+z+2*r)
    R0 = 1+2*r+A0*(q-1)-(1+r)*B1+alpha*(1+z)
    Z0 = z+A0*r*t0+(r-1)*B0+2*(mu0-beta)*(1+2*r)
    assert I1 < F('1.043662335')
    assert min(L0, R0, Z0) > F('3.137435092')
    assert F('3.137435092') / F('1.043662335') > F('3.00617832')
    return dict(informed_upper=upper_bound(I1), left_lower=lower_bound(L0),
                right_lower=lower_bound(R0), extra_lower=lower_bound(Z0),
                guaranteed_lower='3.00617832')


def main():
    small = [check(n, k, True) for n in range(2, 8) for k in range(1, n)]
    report = dict(limit=limit(), finite=check(56, 22),
                  small_graphs=len(small), small_posteriors=sum(x['posteriors'] for x in small),
                  small_first_choices=sum(x['first'] for x in small),
                  small_second_choices=sum(x['second'] for x in small))
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()

