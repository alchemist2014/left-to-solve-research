"""Exact compressed phase enumeration, preserving every integrality test over C4^3."""
import json
from itertools import product

positions=list(product(range(4),repeat=3))
def par(x):
    return sum(((a&1)<<i) for i,a in enumerate(x))

def oneblock(J,e,phase):
    # One generator from each conjugate pair of order-four characters squaring to J.
    ls=[l for l in range(8) if l<(l^J)]
    vals=[]
    for x in positions:
        val=0
        for j,l in enumerate(ls):
            exponent=sum((J>>i&1)*x[i]+2*(l>>i&1)*x[i] for i in range(3))
            exponent+=e+2*(phase>>j&1)
            val += (2,0,-2,0)[exponent%4]
        vals.append(val)
    return vals


def witness(vec):
    counts=[0]*64
    for i,x in enumerate(positions):
        for j,y in enumerate(positions[:i+1]):
            k=((x[0]+y[0])%4*4+(x[1]+y[1])%4)*4+(x[2]+y[2])%4
            counts[k]+=vec[i]*(vec[i]-1)//2 if i==j else vec[i]*vec[j]
    assert len(set(counts))==1 and min(vec)>=0 and sum(vec)==256
    return dict(multiplicities=vec,mass=sum(vec),strict_pairs_per_residue=counts[0])


def count(r,data):
    total=0
    hmask_count=0
    cert=None
    # Fix the parity of the four sign switches on each of seven blocks.
    # The remaining eight choices in a block change each numerator by a multiple
    # of 32 for 4|r, and this change mod 64 is constant over each parity fiber.
    strata={}
    for J in range(1,8):
        for low in range(2):
            for h in range(2):
                opts=[row for k,row in enumerate(data[J,low]) if k.bit_count()%2==h]
                ref=opts[0]
                deltas={}
                for k,row in enumerate(opts):
                    bypar=[None]*8
                    for i,x in enumerate(positions):
                        z=par(x)
                        d=(r*(row[i]-ref[i]))%64
                        assert d in (0,32)
                        if bypar[z] is None:bypar[z]=d
                        assert bypar[z]==d
                    mask=sum((v//32)<<z for z,v in enumerate(bypar))
                    deltas.setdefault(mask,[]).append(k)
                strata[J,low,h]=(ref,deltas,opts)
    for mask in range(128):
        low=[(r**4+r**2*sum((-1)**((mask>>(J-1)&1)+((J&par(x)).bit_count()&1))
                                 for J in range(1,8))) for x in positions]
        for hm in range(128):
            blocks=[strata[J,mask>>(J-1)&1,hm>>(J-1)&1] for J in range(1,8)]
            residual=[None]*8
            for i,x in enumerate(positions):
                n=(low[i]+r*sum(b[0][i] for b in blocks))%64
                z=par(x)
                if n%32 or residual[z] not in (None,n):break
                residual[z]=n
            else:
                target=sum((v//32)<<j for j,v in enumerate(residual))
                dp={0:(1,[])}
                for row,delta,opts in blocks:
                    nd={}
                    for state,(n,trail) in dp.items():
                        for change,ids in delta.items():
                            new=state^change
                            m,old=nd.get(new,(0,trail+[ids[0]]))
                            nd[new]=(m+n*len(ids),old)
                    dp=nd
                if target not in dp:continue
                good,path=dp[target]
                total+=good
                hmask_count+=1
                if cert is None and r==4:
                    nums=[low[i]+r*sum(b[2][j][i] for j,b in zip(path,blocks)) for i in range(64)]
                    assert all(n%64==0 for n in nums)
                    cert=witness([n//64 for n in nums])
    return dict(r=r,expansions_accounted_for=2**35,
                viable_parity_strata=hmask_count,valid_vectors=total,witness=cert)


if __name__=='__main__':
    data={(J,e):[oneblock(J,e,j) for j in range(16)] for J in range(1,8) for e in range(2)}
    rows=[count(r,data) for r in (4,8,12,16)]
    assert [r['valid_vectors'] for r in rows]==[2**17,17*2**27,2**17,2**35]
    print(json.dumps(rows,indent=2))
