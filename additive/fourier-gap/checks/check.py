"""Exact cyclic companion to the Fourier gap argument. Python 3.9+."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, lcm
import json


def conv(a, b):
    """Multiplication modulo X^m - 1 in increasing degree order."""
    m = len(a)
    assert m == len(b)
    return [sum(v*b[i-j] for j,v in enumerate(a)) for i in range(m)]


def rev(a):
    return a[:1] + a[:0:-1]


def difference(a):
    return [x - a[i-1] for i,x in enumerate(a)]


def lazy(a):
    # Four times the probability transition on a cycle.
    m = len(a)
    return [a[i-1]+2*x+a[(i+1)%m] for i,x in enumerate(a)]


def window(a, width):
    """Circular convolution with [0,width), independently of conv()."""
    total = sum(a[-width:])
    out = []
    for i,x in enumerate(a):
        total += x-a[i-width]
        out.append(total)
    return out


def multiply(a, intervals, sign):
    m = len(a)
    out = [0]*m
    for start,width in intervals:
        anchor = (start if sign==1 else 1-start-width) % m
        v = window(a,width)
        out = [t+v[i-anchor] for i,t in enumerate(out)]
    return out


def walks(m,h):
    # I - sum c_j P^j, j=1,...,m, using P = (2I+S+S^-1)/4.
    # Compute the same kernel with a walk recurrence and binomial counts.
    a = [1]+[0]*(m-1)
    weights = []
    c = F(1,h)
    for j in range(1,m+1):
        a = lazy(a)
        b = [0]*m
        for i in range(2*j+1):
            b[(i-j)%m] += comb(2*j,i)
        assert a == b and sum(a) == 4**j and c > 0
        weights.append(c/4**j)
        c *= F(h*j-1,h*(j+1))
    denominator = lcm(*(x.denominator for x in weights))
    kernel = [denominator]+[0]*(m-1)
    a = [1]+[0]*(m-1)
    for w in weights:
        a = lazy(a)
        factor = int(w*denominator)
        kernel = [x-factor*y for x,y in zip(kernel,a)]
    assert all(x < 0 for x in kernel[1:]) and sum(kernel)>0
    return kernel, denominator, weights


def small(m):
    counts = Counter()
    kernels = {h:walks(m,h) for h in range(2,7)}
    for subset in product(range(2), repeat=m):
        size = sum(subset)
        if not size:
            continue
        counts['nonempty_sets'] += 1
        A = list(subset)
        Ar = rev(A)
        autocorr = conv(A,Ar)
        assert autocorr[0] == size and sum(autocorr) == size*size
        gaps = [d for d,n in enumerate(autocorr) if n == 0]
        if gaps:
            counts['sets_with_gap'] += 1
        counts['gap_points'] += len(gaps)
        # Verify the circular sliding sums independently for all widths.
        for width in range(1,m+1):
            assert window(A,width) == conv(A,[1]*width+[0]*(m-width))
        # Enumerate all h and all sign counts, including the endpoints.
        power = autocorr
        sections = [A, Ar]
        for h in range(2,7):
            power = conv(power,autocorr)
            sections = [conv(row,A) for row in sections]+[conv(sections[-1],Ar)]
            expected = [2*x-power[i-1]-power[(i+1)%m] for i,x in enumerate(power)]
            for signed in sections:
                assert sum(signed)==size**h
                jump = difference(signed)
                assert conv(jump,rev(jump)) == expected
                counts['signed_identities'] += 1
            if not gaps:
                continue
            kernel,den,weights = kernels[h]
            test = conv(kernel,autocorr)
            neighbour = lazy(autocorr)
            for d in gaps:
                assert test[d] < 0
                dist = min(d,m-d)
                assert F(-test[d],den) >= weights[dist-1]*size
                counts['negative_tests'] += 1
                # The integer Laplacian has no tail at non-neighbours.
                if h == 2 and neighbour[d] == 0:
                    counts['local_zero_controls'] += 1
                if h == 2:
                    # Direct exponent histogram in the ring Z[X]/(X^m-1).
                    # For each shift T the sum over m frequencies is zero
                    # at a gap. Each noncentral orbit gives a full regular
                    # subgroup polygon, including nonprimitive frequencies.
                    for T in range(m):
                        for r,n in enumerate(autocorr):
                            if n:
                                step = gcd(m,r-d)
                                assert step < m
                                offset = (T*r)%m
                                direct = sorted((offset+k*(r-d))%m for k in range(m))
                                polygon = [i for i in range(offset%step,m,step) for _ in range(step)]
                                assert direct == polygon
                        counts['shifted_gap_tests'] += 1
    return dict(m=m, **counts)


def ratio_tests():
    # a_j/a_0 for the absolutely continuous symbol |sin(theta/2)|^(2/h).
    # The normalized noncentral weights w_j=-a_j/a_0 are positive.
    # Compare the recursion to the product, then use a_0 >= 1/2.
    total = 0
    for h in range(2,13):
        ratio = F(1,h+1)
        telescoping = F(1)
        for j in range(1,257):
            assert ratio == telescoping/(h*j+1)
            assert telescoping >= F(1,2*j-1)
            assert ratio/2 >= F(1,4*h*j*j)
            ratio *= F(h*j-1,h*(j+1)+1)
            telescoping *= F(h*j-1,h*j+1)
            total += 1
    return total


def large(h):
    w = 192*h
    m = 32*w
    center = 3*w
    unit = [1]+[0]*(m-1)
    triangular = window(window(unit,w),w)
    raw_center = sum(x*x for x in triangular)
    raw_side = sum(t*triangular[i-1] for i,t in enumerate(triangular))
    mass = F(raw_center,w**4)
    leak = F(raw_center-raw_side,2*w**4)
    assert mass == F(2*w*w+1,3*w**3) and leak == F(1,2*w**3)
    shapes = [
        [(0,w)],
        [(0,w//2),(3*w//4,w//4)],
        [(0,w),(8*w,w)],
        [(0,w//2),(8*w+1,w//4)],
    ]
    rows = []
    for intervals in shapes:
        marks = multiply(unit,intervals,1)
        assert set(marks) == {0,1}
        n = sum(marks)
        autocorr = multiply(marks,intervals,-1)
        assert sum(autocorr) == n*n
        assert not any(autocorr[center-2*w+2:center+2*w-1])
        rho = F(sum(autocorr[:w+1])+sum(autocorr[-w:]),n*n)
        assert rho >= F(1,2)
        gap_bound = rho/(144*h*w*w)
        L = (gap_bound-leak)/mass
        assert L == (rho*w-72*h)/(48*h*(2*w*w+1)) and L > 0
        assert sum(marks[::2]) == sum(marks[1::2])
        values = []
        for neg in range(h+1):
            sums = unit
            for j in range(h):
                sums = multiply(sums,intervals,-1 if j<neg else 1)
            assert sum(sums) == n**h
            jump = difference(sums)
            r = [v if i%2 else 0 for i,v in enumerate(jump)]
            assert sum(r)==0 and any(r)
            R = F(sum(map(abs,r)),n**h)
            filtered = window(window(r,w),w)
            Q = F(sum(x*x for x in filtered),raw_center*n**(2*h))
            assert L**h <= Q <= R**2
            values.append((Q,R))
        # Reflection exchanges odd and even coefficients of the jump.
        rows.append(dict(intervals=intervals, rho=str(rho), L=str(L),
                         sign_counts=len(values), min_squared_error=str(min(x[0] for x in values)),
                         max_squared_error=str(max(x[0] for x in values)),
                         min_return_bound=str(min(x[1] for x in values)),
                         max_return_bound=str(max(x[1] for x in values))))
    return dict(h=h,m=m,w=w,center=center,shapes=rows)


def controls():
    # A uniform cycle has no gap and zero jump. A two-point block
    # of output counts can give an exact return at the half-period.
    uniform = [1]*16
    assert not any(difference(conv(uniform,uniform)))
    assert all(conv(uniform,uniform))
    block = [1,1]+[0]*14
    jump = difference(block)
    assert any(jump) and not any(jump[1::2])
    # The elementary bound becomes nonpositive with too narrow a bump.
    assert F(1,2)*(96*2)-72*2 < 0
    return dict(no_gap='uniform cycle', even_endpoints='one pair of equal output counts',
                insufficient_width='w=96h and rho=1/2')


def common():
    def dilate(a,d):
        m = len(a)
        s = [0]*m
        for i,v in enumerate(a):
            s[(i*d)%m] += v
        return s
    lists = [(1,-1,2,2), (1,1,-2,-2), (2,-2,3,-3), (1,1,1,-2,-2,2)]
    counts = Counter()
    for mod in range(3,11):
        unit = [1]+[0]*(mod-1)
        kernels = {m:walks(mod,m)[0] for m in (2,3)}
        for A in product((0,1), repeat=mod):
            if not sum(A):
                continue
            for weights in lists:
                signed = unit
                for weight in weights:
                    signed = conv(signed,dilate(A,weight))
                jump = difference(signed)
                counts['forms'] += 1
                abs_counts = Counter(map(abs,weights))
                m = gcd(*abs_counts.values())
                grouped = unit
                for d,r in abs_counts.items():
                    for _ in range(r//m):
                        grouped = conv(grouped,dilate(A,d))
                autocorr = conv(grouped,rev(grouped))
                power = unit
                for _ in range(m):
                    power = conv(power,autocorr)
                expected = [2*x-power[i-1]-power[(i+1)%mod] for i,x in enumerate(power)]
                assert conv(jump,rev(jump)) == expected
                test = conv(kernels[m],autocorr)
                for i,x in enumerate(autocorr):
                    if not x:
                        assert test[i]<0
                        counts['grouped_gap_tests'] += 1
    # The chosen grouping really matters. The negative control forces
    # m=2 for a form lacking the multiplicity condition.
    marks = [1,1]+[0]*9
    one = conv(marks,dilate(marks,2))
    bad = conv(marks,marks)
    assert conv(one,rev(one)) != conv(bad,rev(bad))
    return dict(coefficients=lists, **counts)


if __name__ == '__main__':
    small_rows = [small(m) for m in range(3,11)]
    totals = Counter()
    for row in small_rows:
        totals.update({k:v for k,v in row.items() if k!='m'})
    large_rows = [large(h) for h in range(2,7)]
    count = sum(shape['sign_counts'] for row in large_rows for shape in row['shapes'])
    print(json.dumps(dict(small_totals=totals, small=small_rows,
                          ratio_tests=ratio_tests(), large_cases=count,
                          large=large_rows, common=common(), controls=controls()),indent=2))
