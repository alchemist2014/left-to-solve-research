"""Order and size of central cyclotomic cosets from direct integer permutations."""
import json

def cycles(base, rank):
    modulus=base**rank+1
    visited=bytearray(modulus)
    result=[]
    for start in range(1,modulus):
        if visited[start]:
            continue
        point=start
        size=0
        while not visited[point]:
            visited[point]=1
            size+=1
            point=point*base%modulus
        assert point==start
        result.append((start,size))
    return result[::-1]

def transport(a,b,q,m):
    value=a-1
    pos=1
    image=1
    for _ in range(m):
        value,digit=divmod(value,b)
        image+=(digit+(q-b)//2)*pos
        pos*=q
    assert value==0
    return image

def run():
    records=[]
    for q in range(3,17):
        m=1
        while q**m<=750000:
            leaders=cycles(q,m)
            for b in range(2+(q%2),q,2):
                low=cycles(b,m)
                projected=[(transport(a,b,q,m),s) for a,s in low]
                assert leaders[:len(low)]==projected
                records.append([q,m,b,len(low),len(leaders)])
            m+=1
    return records
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
