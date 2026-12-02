"""Compare the predicted largest odd-base leaders and periods with full modular scans."""
from alphabet import cycles
import json

def image(b,m,q):
    digits=[((b-1)>>i)&1 for i in reversed(range(m))]
    # The lexicographically least binary rotation begins at a zero immediately
    # after a one. Put the difference at this preceding transition first.
    previous=1
    value=0
    for bit in digits:
        value=q*value+(q//2+bit-previous)
        previous=bit
    return value+1

def run():
    rows=[]
    for q in (3,5,7,9,11,13,15):
        m=1
        while q**m<=2000000:
            observed=cycles(q,m)
            expected=[((q**m+1)//2,1)]
            expected.extend((image(b,m,q),s) for b,s in cycles(2,m))
            assert observed[:len(expected)]==expected,(q,m,observed[:6],expected[:6])
            rows.append([q,m,len(expected)])
            m+=1
    return rows

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
