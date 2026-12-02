"""Exact overlap and cumulative estimates used in the prefix proof."""
from collections import Counter
from itertools import combinations
import json


def main():
    sets = cdf_tests = scales = 0
    for top in range(1,13):
        for mask in range(1 << (top-1)):
            a = [v for v in range(1, top) if mask>>(v-1)&1] + [top]
            n = len(a)
            sets += 1
            r = Counter(y-x for x,y in combinations(a,2))
            surplus = sum(max(0,count-2) for count in r.values())
            for h in range(1,top+1):
                bins = [sum(v<=j<v+h for v in a) for j in range(top+h)]
                energy=sum(c*c for c in bins)
                assert sum(bins)==n*h
                assert energy==n*h+2*sum((h-t)*c for t,c in r.items() if t<h)
                assert energy<=2*h*h+(n-2+2*surplus)*h
                assert (top+h)*energy >= (n*h)**2
                scales+=1
                mass=0
                for t in range(top+1):
                    assert mass>=h*sum(v<=t-h for v in a)
                    mass+=bins[t]
                    cdf_tests+=1
    print(json.dumps(dict(sets=sets,maximum_mark=12,scales=scales,cumulative_bounds=cdf_tests),indent=2))


if __name__=='__main__':
    main()
