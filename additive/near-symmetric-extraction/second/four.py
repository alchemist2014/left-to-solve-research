"""Finite integer inequalities in the four-omission proof, 2 <= b < 1536."""
from math import comb
from json import dumps


def run():
    tested=0
    without_pair_sums=[]
    failures=[]
    for b in range(2,1536):
        for m in range(4,min(b,4*(b-1).bit_length())):
            for k in range(2+(b+1)%2,b+1,2):
                r=(b+k-1)//2+m
                f=2*r
                den=b*b-f*(b-k)
                L=min(b,f*k//den) if den>0 else b
                tested+=1
                if m>=L or L*(2*r-b)**m < (2*r)**m:
                    continue
                if b>=r:
                    num=comb(2*r-b,m)
                    div=2**m*comb(r,m)
                else:
                    num=sum(comb(b,j)*comb(r-b,m-j)*2**(m-j)
                            for j in range(0,min(m,b)+1) if m-j <=r-b)
                    div=2**m*comb(r,m)
                if L*num<div:
                    continue
                without_pair_sums.append((b,k,m))
                if comb(k,2)>b:
                    L=min(L,b-1)
                if m<L and L*num>=div:
                    failures.append((b,k,m))
    assert not failures
    return dict(b_max=1535,checked=tested,cases_using_restricted_sum_refinement=without_pair_sums)


if __name__ == '__main__':
    print(dumps(run(),indent=2))
