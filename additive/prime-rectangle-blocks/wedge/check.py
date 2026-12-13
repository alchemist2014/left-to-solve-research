"""Exact bounded checks of the valuation wedge, kernels and signed tails."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd
from json import dumps


def factors(n):
    primes = {}
    p = 2
    while n > 1:
        if n % p:
            p += 1
        else:
            primes[p] = primes.get(p, 0) + 1
            n //= p
    return primes


def add(v, a, scale=1):
    return tuple(x + scale*y for x,y in zip(v,a))


def box(hi):
    return product(*(range(n+1) for n in hi))


def reciprocal(mask, n):
    # Reciprocal of the reversed one-variable mask, through degree n.
    c = [1]
    for t in range(1,n+1):
        c.append(-sum(c[t-d] for d in mask if 0 < d <= t))
    return c


def boundary(P,C,B,F,G,offset):
    """Compare the direct coupled inversion with two separate mask inversions."""
    fp,fc,fb = map(factors,(P,C,B))
    assert gcd(P,B) == 1 and set(fc) <= set(fp)
    A = tuple(fp.values())
    U = tuple(fc.get(p,0) for p in fp)
    V = tuple(fb.values())
    assert F[0] == G[0] == 0
    f,g = F[-1],G[-1]
    # M(v,w)=1 iff v>=-dv and w>=-dw, otherwise 0.
    dv = tuple((offset+i)%3 for i in range(len(A)))
    dw = tuple((offset+2*i)%3 for i in range(len(V)))
    L = max(dv+dw)
    max_v = tuple((L+4)*u+(f+1)*a for a,u in zip(A,U))
    max_w = tuple((g+2)*t for t in V)
    top = add(tuple(f*a for a in A),U,g),tuple(g*t for t in V)
    shifts = [(add(tuple(i*a for a in A),U,j),tuple(j*t for t in V))
              for i,j in product(F,G) if (i,j)!=(f,g)]
    rev = [(add(top[0],x,-1),add(top[1],y,-1)) for x,y in shifts]

    def covers(z,delta):
        return all(x+d >= 0 for x,d in zip(z,delta))

    @lru_cache(None)
    def direct(v,w):
        if not covers(v,dv) or not covers(w,dw):
            return 0
        source = covers(add(v,top[0],-1),dv) and covers(add(w,top[1],-1),dw)
        return int(source)-sum(direct(add(v,x,-1),add(w,y,-1)) for x,y in rev)

    def depth(z,delta,a):
        return min((x+d)//u for x,d,u in zip(z,delta,a))

    cf = reciprocal(tuple(f-i for i in F),max(max_v)+L+f+2)
    cg = reciprocal(tuple(g-j for j in G),max(max_w)+L+g+2)

    def X(v):
        return sum(cf[:max(0,depth(v,dv,A)-f+1)])

    def separate(v,w):
        k = depth(w,dw,V)
        return sum(cg[t]*X(add(v,U,-g-t)) for t in range(k-g+1))

    cells = stable = unstable = zeros = negatives = invalid = 0
    for v,w in product(box(max_v),box(max_w)):
        a = direct(v,w)
        assert a == separate(v,w)
        cells += 1
        negatives += a < 0
        assert sum(direct(add(v,U,j),add(w,V,j)) for j in G) == X(v)
        y = sum(direct(add(v,A,i),w) for i in F)
        y_inf = sum(cg[:max(0,depth(w,dw,V)-g+1)])
        k = depth(w,(0,)*len(V),V)
        if all(x >= (k+L+1)*u for x,u in zip(v,U)):
            assert y == y_inf
            stable += 1
            if X(v) == 1 and y_inf == 1:
                # Some synthetic boundaries violate the required positivity.
                if any(direct(add(add(v,A,i),U,j),add(w,V,j))<0
                       for i in F for j in G):
                    invalid += 1
                    continue
                assert a == 1
                zeros += 1
        else:
            unstable += y != y_inf
    tau = max(Q(u,a) for u,a in zip(U,A))
    return dict(P=P,C=C,B=B,F=F,G=G,delta_v=dv,delta_w=dw,max_v=max_v,
                max_w=max_w,cells=cells,stable=stable,initial_disagreements=unstable,
                active_checks=zeros,negative_cells=negatives,invalid_windows=invalid,
                size_condition=B**((len(F)-1)*tau.denominator)>P**tau.numerator)


def tails(beta,first,arrival,plateau,k):
    if k <= first:
        return beta**(-first)*(arrival+plateau/(beta-1))
    return beta**(1-k)*plateau/(beta-1)


def wedge(beta,gamma,A,B,f,g,i0,j0,K,step):
    # 1. Sum the rows using exact horizontal tails and a geometric remainder.
    I = max(K,i0+1)
    J = max(j0+1,(I-K+step-1)//step) if step else j0+1
    def u(i):
        return 0 if i<i0 else f if i==i0 else A
    def v(j):
        return 0 if j<j0 else g if j==j0 else B
    def H(k):
        return tails(beta,i0,f,A,k)
    rows = sum(gamma**(-j)*v(j)*H(K+step*j) for j in range(J))
    rows += gamma**(-J)*B*H(K+step*J)/(1-1/(gamma*beta**step))
    # 2. Enumerate the finite rectangle literally, then add two exterior pieces.
    I = max(I,K+step*J)
    rectangle = sum(beta**(-i)*gamma**(-j)*u(i)*v(j)
                    for i in range(I) for j in range(J) if i>=K+step*j)
    right = beta**(-I)*A/(1-1/beta)
    rectangle += right*sum(gamma**(-j)*v(j) for j in range(J))
    rectangle += right*gamma**(-J)*B/(1-1/(gamma*beta**step))
    if not step:
        rectangle += sum(beta**(-i)*u(i) for i in range(K,I))*gamma**(-J)*B/(1-1/gamma)
    assert rows == rectangle
    return rows


def signed_tests():
    hit = zero = tight = 0
    for i0,j0,K,step in product(range(4),range(4),range(3),range(4)):
        for beta,gamma in ((Q(5,4),Q(4,3)),(Q(2),Q(3,2))):
            for slack in (0,1):
                A = beta-1+slack
                B = gamma*beta**step-1+slack
                for f,g in product((-1,Q(0),A),(Q(-1),Q(0),B)):
                    answer = wedge(beta,gamma,A,B,f,g,i0,j0,K,step)
                    assert answer >= 0
                    zero += answer == 0
                    tight += slack == 0
                    hit += 1
    return dict(coefficients=hit,at_both_thresholds=tight,zero=zero)


def spectrum(phi,p):
    # Direct vanishing test at primitive p-th roots for a p^2 grid.
    # Phi has no nonzero spectrum divisible by p iff all sums on
    # classes modulo p coincide, by inversion on Z/p.
    assert len(phi)==p*p and sum(phi)==p*p and min(phi)>=0
    assert [sum(phi[i::p]) for i in range(p)] == [p]*p


def cyclic_grids(phi,psi):
    """Add centers literally, then recover both parts by modular inverses."""
    count = 0
    for i,j in ((0,0),(0,1),(1,0)):
        n,m = 9**(i+1),25**(j+1)
        seen = {}
        for a,b in product(range(n),range(m)):
            key = (a*m+b*n)%(n*m)
            assert key not in seen
            seen[key] = (phi[a%9]-1)*(psi[b%25]-1)
        assert len(seen)==n*m and sum(seen.values())==0
        for x,value in seen.items():
            px,qx = (x*pow(m,-1,n))%n,(x*pow(n,-1,m))%m
            assert value == (phi[px%9]-1)*(psi[qx%25]-1)
        count += len(seen)
    return count


def controls():
    # A genuine nonnegative kernel on G_9 with a larger value away from 0.
    phi = [Q(1)]*9
    phi[0],phi[3],phi[6] = Q(4,3),Q(5,3),Q(0)
    psi = [Q(1)]*25
    psi[::5] = [Q(5)]+[Q(0)]*4
    spectrum(phi,3)
    spectrum(psi,5)
    centers = cyclic_grids(phi,psi)
    beta,gamma=Q(5,4),Q(15,4)
    assert beta<phi[0] and gamma*beta<psi[0]
    # Horizontal center 1/27 first occurs at i=1, vertical 1/5 at j=0.
    bad = wedge(beta,gamma,phi[0]-1,psi[0]-1,phi[3]-1,psi[5]-1,1,0,1,1)
    assert bad<0
    phi = phi[3:]+phi[:3]
    spectrum(phi,3)
    centers += cyclic_grids(phi,psi)
    good = wedge(beta,gamma,phi[0]-1,psi[0]-1,phi[3]-1,psi[5]-1,1,0,1,1)
    assert good>=0
    # If the slope is ignored, separate peak bounds alone do not suffice.
    no_slope = wedge(Q(3,2),Q(5,2),Q(1),Q(2),Q(1),Q(-1),0,0,0,1)
    assert no_slope<0
    return dict(crt_centers=centers,misplaced_peak=str(bad),peak_moved_to_zero=str(good),
                missing_slope_factor=str(no_slope))


def main():
    examples = [
        (2,4,5,(0,1),(0,1)),(2,4,3,(0,1),(0,1)),
        (4,16,17,(0,1),(0,1)),(6,36,55,(0,1),(0,1)),
        (2,16,17,(0,2),(0,1,2)),(2,8,5,(0,1,2),(0,2)),
        (2,256,7,(0,1,4,5),(0,1)),(6,1,35,(0,1),(0,2,4)),
        (6,4,5,(0,1),(0,1)),(2,2,3,(0,1),(0,1)),
        (6,2**2*3**4,37,(0,1),(0,1))]
    tests = [boundary(*case,k) for case in examples for k in (0,1,2)]
    fields = ("cells","stable","initial_disagreements","active_checks","negative_cells",
              "invalid_windows")
    assert any(t["negative_cells"] for t in tests)
    assert any(t["initial_disagreements"] for t in tests)
    result = dict(array_cases=tests,totals={f:sum(t[f] for t in tests) for f in fields},
                  signed=signed_tests(),controls=controls())
    print(dumps(result,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
