"""Rule out every signed set below the proposed radius by exact modular masks."""
import json

def check(n):
    modulus=2**n+9
    radius=11*(2**n)//32+3
    bits=(1<<modulus)-1
    nodes=0
    def search(start,left,sums):
        nonlocal nodes
        nodes+=1
        if not left: return True
        for x in range(start,radius-left+1):
            other=((sums<<x)&bits)|(sums>>(modulus-x))
            if not other&sums and search(x+1,left-1,sums|other): return True
        return False
    has_smaller=search(1,n,1)
    return dict(rank=n,candidate=radius,lower_radius_witness=has_smaller,visited=nodes)

if __name__=='__main__':
    print(json.dumps([check(n) for n in range(5,8)],indent=2))
