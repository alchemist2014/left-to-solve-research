"""Count ordinary solutions under all nine locally omitted cubic-class choices."""
from math import isqrt
from itertools import product
import json


def generator(p):
    divisors = {q for q in range(2,p) if (p-1)%q==0 and all(q%i for i in range(2,isqrt(q)+1))}
    return next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in divisors))


def codes(p,H,D):
    roots = [x for x in range(p) if (x*x+D*x+pow(H,-1,p))%p==0]
    if len(roots)==1: return None
    if roots:
        if (p-1)%3: return None
        a,b=roots
        tags={x:pow(((x-a)*pow((x-b)%p,-1,p))%p,(p-1)//3,p)
              for x in range(1,p) if x not in roots}
    else:
        if (p+1)%3: return None
        # alpha^2=-D*alpha-1/H, beta=-D-alpha
        q=pow(H,-1,p)
        def mul(v,w):
            a,b=v; c,d=w
            return ( (a*c-q*b*d)%p, (a*d+b*c-D*b*d)%p )
        def power(base,n):
            out=(1,0)
            while n:
                if n%2: out=mul(out,base)
                base=mul(base,base);n//=2
            return out
        tags={}
        for x in range(1,p):
            theta=mul((x,-1),power(((x+D)%p,1),p*p-2))
            tags[x]=power(theta,(p+1)//3)
    classes=sorted(set(tags.values()));assert len(classes)==3
    return ('split' if roots else 'nonsplit',{x:classes.index(v) for x,v in tags.items()})


def test(p):
    g=generator(p);v=p*(p-1)
    raw={}
    for log in range(p-1):
        x=pow(g,log,p);raw[x]=log+(p-1)*((log-x)%p)
    for b in range(1,p):
        H=pow(g,2*b,p);D=2*b%p
        out=codes(p,H,D)
        if out:break
    else:raise AssertionError(p)
    group,tags=out
    marks={(raw[x]+b-1)%v+1:x for x in tags}
    low={s:x for s,x in marks.items() if v<30*s and 10*s<v}
    sums={s:x for s,x in marks.items() if v<10*s and 10*s<3*v}
    # Exclude interval endpoints throughout, count physically by addition alone.
    total=0; counts=[[0]*3 for _ in range(3)]
    for s,x in low.items():
        for t,y in low.items():
            if t==s:continue
            for u,z in low.items():
                if u in (s,t):continue
                w=sums.get(s+t+u)
                if w is None:continue
                assert (x+y+z+D)%p==w==H*x*y*z%p
                total+=1
                for miss in range(3):
                    if miss in (tags[x],tags[y],tags[z]):continue
                    for miss_w in range(3):
                        if tags[w]!=miss_w:counts[miss][miss_w]+=1
    return dict(p=p,translation=b,group=group,low=len(low),all_distinct=total,
                by_source_and_output_omitted_class=counts)


if __name__=='__main__':
    rows=[test(p) for p in (1009,1013,2011,2027)]
    print(json.dumps(rows,indent=2))
