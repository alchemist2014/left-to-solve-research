"""All signed centered upper triples over a full binary interval with small slack."""
from itertools import product
import json

rows={}
for t in (2,4,6,8,10,12):
    direct=0; extras=[]
    for b in (1,3):
        for x,y,z in product(range(t+1),repeat=3):
            if 2*z>=t or (x%2==y%2==z%2==0):continue
            positions=[]
            for i,j,k in product(range(2),repeat=3):
                j0=i*b+2*j+4*k
                positions.append((j0%8,i*x+j*y+k*z-t*(j0//8)))
            R=[v for _,v in sorted(positions)]
            if sorted(R)!=R or R[0]!=0 or R[-1]>t:continue
            if b==1 and y>=x and z>=x+y:
                direct+=1
            else: extras.append([b,x,y,z])
    rows[t]={'already_first_kind':direct,'other_valid_triples':extras}
print(json.dumps(rows,indent=2))
