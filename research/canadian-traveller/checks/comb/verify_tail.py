"""Exhaustive check of the interval of extra arms. Python 3.11+, stdlib only."""
import json
from fractions import Fraction as F
from math import lcm

if not __debug__:
    raise RuntimeError('Enable assertions to run the checks.')

if __package__:
    from .verify_comb import components, log_bounds, physical, lower_bound, upper_bound
else:
    from verify_comb import components, log_bounds, physical, lower_bound, upper_bound


p, q, r, z, w, h, beta = map(F, [
    '1.1054721', '1.81565856', '1.03997262', '2.11426404', '2.14954437',
    '1.279537657', '0.145826137'
])
alpha = beta * (z-2*r)/r
assert 1 < r < p < h < q < 2*r < z < w


def limits():
    d0, d1 = log_bounds(w/z)
    e0, e1 = log_bounds((1+w)/(1+z))
    H0, H1 = beta+r*(d0-e1), beta+r*(d1-e0)
    F0, F1 = alpha+e0-2*(H1-beta), alpha+e1-2*(H0-beta)
    G0, G1 = (1+z)*alpha+(w-z)-2*r*d1, (1+z)*alpha+(w-z)-2*r*d0
    c0, c1 = log_bounds((1+p)/2)
    a0, a1 = log_bounds((1+q)/(1+p))
    assert a1 < 1
    A0, A1 = (c0+F0)/(1-a0), (c1+F1)/(1-a1)
    b0, b1 = log_bounds(q*(1+h)/(h*(1+q)))
    t0, _ = log_bounds(q/h)
    B0, B1 = A0*r*b0, A1*r*b1
    S0, S1 = p-1+A0*(q-p), p-1+A1*(q-p)
    mu0 = r*(1-A1-B1)/(2*r+1)
    assert F('0.079') < A0 < A1 < F('0.08')
    assert A0*(z-q) > alpha*(1+z) and A0 > 1-2*r/w
    assert mu0 > F('0.3') > F('0.16') > H1
    I1 = S1-A0+r*B1+(1-A0-B0)*(2*r*r+1)/(2*r+1)+G1
    R0 = 1+2*r+A0*(q-1)-(1+r)*B1+G0
    L0 = 1+2*r+S0-2*r*A1+2*A0*r*t0-(1+r)*B1+G0+2*r*F0
    Z0 = w+A0*r*t0+(r-1)*B0+2*(mu0-H1)*(1+2*r)
    assert I1 < F('1.043615037024')
    assert min(L0,R0,Z0) > F('3.137301376585')
    assert min(L0,R0,Z0)/I1 > F('3.00618644')
    return dict(informed_upper=upper_bound(I1), ordinary_lower=lower_bound(L0),
                right_lower=lower_bound(R0), extra_lower=lower_bound(Z0),
                ratio_lower=lower_bound(min(L0,R0,Z0)/I1))


def build(n, k, m):
    """Uniform subdivisions on [1,p], [p,q] and [z,w]."""
    assert 1 <= k < n and m >= 2
    x = [1 + j*(p-1)/k for j in range(k+1)] + [p+j*(q-p)/(n-k) for j in range(1, n-k+1)]
    y = [z+j*(w-z)/(m-1) for j in range(m)]
    c = [0] + [(v-u)/(1+v) for u, v in zip(x, x[1:])]
    betas = [beta] + [r*(v-u)/(v*(1+v)) for u, v in zip(y, y[1:])]
    alphas = [b*(v-2*r)/r for b, v in zip(betas, y)]
    H, Fsum = sum(betas), sum(alphas)
    G = sum(a*(1+v) for a, v in zip(alphas, y))
    A = (sum(c[:k+1])+Fsum)/(1-sum(c[k+1:]))
    a = c[:k+1] + [A*v for v in c[k+1:]]
    b = [r*v/d if d > h else F(0) for v, d in zip(a, x)]
    B = sum(b)
    T = sum(v*(1+d) for v, d in zip(b, x))
    S = p-1+A*(q-p)
    nu = (1-A-B)/(2*r+1)
    mu = r*nu
    assert sum(a)+Fsum == A and 0 <= B <= A < F(1,2)
    assert A*(z-q) > alpha*(1+z) and A > 1-2*r/w and mu > H
    arms = {f'v{i}': v for i, v in enumerate(x+y)}
    arms.update(d=r, e=r)
    edges = {i: (f'v{i-1}', f'v{i}') for i in range(1, n+m+1)}
    edges.update(X=(f'v{n+m}', 't'), D=('d', 'y'), E=('e', 'y'), Y=('y', 't'))
    prior = {('X','D'): mu-H, ('X','E'): mu-H, ('D','E'): nu}
    for i in range(1, n+1):
        prior[i, 'Y'] = a[i]
        if b[i]:
            prior[i, 'X'] = b[i]
    for i, (a0, b0) in enumerate(zip(alphas, betas), start=n+1):
        prior[i, 'Y'] = a0
        prior[i, 'D'] = prior[i, 'E'] = b0
    assert sum(prior.values()) == 1 and min(prior.values()) > 0
    I = S-A+r*B+(1-A-B)*(2*r*r+1)/(2*r+1)+G
    L = 1+2*r+S-2*r*A+2*T-(1+r)*B+G+2*r*Fsum
    R = 1+2*r+A*(q-1)-(1+r)*B+G
    Z = w+T+(r-1)*B+2*(mu-H)*(1+2*r)
    predicted = {'v0': L, 'd': R, 'e': R}
    for i in range(1, n+1):
        change = x[i]-x[i-1] - (1+x[i])*(a[i]+b[i])
        assert change >= 0
        predicted[f'v{i}'] = predicted[f'v{i-1}'] + change
    for j in range(n+1, n+m+1):
        predicted[f'v{j}'] = Z
    return arms, edges, prior, I, predicted


def check(n, k, m, small):
    arms, edges, prior, I, predicted = build(n, k, m)
    informed, first, tests = components(arms, edges, prior)
    assert informed == I and predicted == first
    scale = lcm(*(v.denominator for v in arms.values()))*1000
    lower = min(first.values())/(I + F(n+m+1, scale))
    report = dict(n=n, k=k, m=m, vertices=len(edges)+2, edges=len(edges)+len(arms),
                  worlds=len(prior), first=len(arms), second=tests,
                  ratio_lower=lower_bound(lower), scale=scale)
    if small:
        dn = lcm(*(v.denominator for v in prior.values()))
        masses = {f: int(mass*dn) for f, mass in prior.items()}
        prices = {a: int(v*scale) for a, v in arms.items()}
        free = physical(prices, edges, masses)
        positive = physical(prices, edges, masses, step=1)
        assert free['online'] == min(first.values()) * dn * scale
        assert free['informed'] == I * dn * scale
        assert F(positive['online'], positive['informed']) >= lower
        report['posteriors'] = free['posteriors']
    return report


def main():
    small = [check(n, k, m, True) for n in range(2, 6) for k in range(1, n)
             for m in range(2, 5)]
    report = dict(limits=limits(), finite=check(56, 22, 8, False),
                  small_maps=len(small), small_posteriors=sum(x['posteriors'] for x in small),
                  small_first_choices=sum(x['first'] for x in small),
                  small_second_choices=sum(x['second'] for x in small))
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()

