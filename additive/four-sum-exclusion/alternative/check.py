"""Assert exact case coverage and expose the four unresolved local branches."""
import sys
from collections import Counter
from itertools import zip_longest

def verify(cases, output):
    rows, calls, live = Counter(), Counter(), set()
    for raw, actual in zip_longest(cases,output):
        assert raw is not None and actual is not None
        kind,e,*rays=map(int,raw.split())
        expected=[kind,rows[kind],e,*rays]
        result=list(map(int,actual.split()))
        assert result[:12]==expected and len(result)==15
        rows[kind]+=1
        for status,value in zip((-1,0,1),result[-3:]):
            assert value
            calls[kind]+=abs(value)
            if value>0:
                assert kind==2
                live.add((e,*rays[:3],status))
    assert rows=={0:12,1:1200,2:4946}
    assert live=={(0,1,3,8,-1),(0,3,1,2,-1),(0,3,1,2,0),(0,3,1,2,1)}
    print('checked',sum(rows.values())*3,'branches,',sum(calls.values()),'calls,',
          len(live),'unresolved branches')
if __name__=='__main__':
    with open(sys.argv[1]) as cases, open(sys.argv[2]) as output:
        verify(cases,output)
