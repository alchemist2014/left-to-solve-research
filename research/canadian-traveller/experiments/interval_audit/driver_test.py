"""Exercise 60 pairs, four ranges and semantically corrupted rehashed inputs."""
from copy import deepcopy
import gzip
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

from .run import check_target, validate_manifest


def digest(data):
    return sha256(data).hexdigest()


def fixture(work):
    vertices = 61
    edges, raw, rows = [], [], []
    sites = {i:i for i in range(vertices)}

    def chain(source, lengths):
        nonlocal vertices
        u = source
        start = len(raw)
        for i,w in enumerate(lengths):
            v = 60 if i+1==len(lengths) else vertices
            vertices += v != 60
            raw.append((u,v,w,1,0))
            u = v
        ids = list(range(start,len(raw)))
        edges.append((source,60,sum(lengths),len(lengths),1,0,*ids,0))
        return len(edges)-1

    def plan(e, groups):
        return dict(checks=0 if not groups else len(groups.split()),
                    length=edges[e][2],path=[e],digest=digest(groups.encode('ascii')))

    for s in range(60):
        if s==0:
            chain(s, [25000,25000])
            chain(s, [15000,15000,17500])
            chain(s, [2500,5000,7500,10000])
        elif s==1:
            chain(s, [2000,5000,5000,5000])
            chain(s, [30000])
        else:
            chain(s, [30000,2500,2500])
        for cap in (10000,25000,50000,None):
            compulsory = surcharge = floor = 0
            if s==0:
                choices = ([plan(0,'1'),plan(1,'3 4'),plan(2,'6 7 8')]
                           if cap==10000 else [plan(2,'6,7,8')])
                floor = 1
            elif s==1:
                choices = [plan(4,''),plan(3,'10,11 12' if cap==10000 else '10,11,12')]
            else:
                compulsory,surcharge = 3, (2 if cap in (10000,25000) else 1)
                choices = [plan(len(edges)-1,'')]
            rows.append(dict(s=s,t=60,cap=cap,opt=choices[-1]['length'],mandatory=compulsory,
                             surcharge=surcharge,base=choices[-1]['checks'],floor=floor,
                             labels=1,plans=choices))

    with (work/'vertices.txt').open('w') as f:
        print(*sites.values(),sep='\n',file=f)
    with (work/'map.txt').open('w') as f:
        print(61,len(edges),61,vertices,len(raw),file=f)
        for k in sites:
            print(k,k,k,file=f)
        for row in edges:
            print(*row,file=f)
    with (work/'raw.txt').open('w') as f:
        print(vertices,len(raw),file=f)
        for row in raw:
            print(*row,file=f)
    return sites,rows


def main(binary,work):
    sites,rows = fixture(work)

    def trial(records):
        data = gzip.compress(b''.join((json.dumps(r)+'\n').encode('ascii') for r in records),mtime=0)
        return check_target(binary,work,work/'raw.txt',data,sites,60)

    def reject(op):
        try:
            op()
        except (ValueError,RuntimeError):
            return
        raise AssertionError('accepted corrupt trial')

    good,lines = trial(rows[::-1])
    if (good['pairs'],good['rows'],good['plans'],good['checks'])!=(60,240,246,14):
        raise AssertionError(good)
    if len(lines.splitlines())!=240:
        raise AssertionError('wrong score count')
    tests=0
    for change in (
        lambda a:a.pop(), lambda a:a.append(a[-1]),
        lambda a:a[1].update(cap=10000), lambda a:a[2].update(cap=25000.0),
        lambda a:a[0].update(labels=False), lambda a:a[0].update(other=1),
        lambda a:a[5]['plans'].pop(0), lambda a:a[7]['plans'].pop(),
        lambda a:[r.update(s=5-r['s']) for r in a if r['s'] in (2,3)],
        lambda a:a[0]['plans'].pop(1), lambda a:a[0]['plans'].reverse(),
        lambda a:a[0].update(s=1), lambda a:a[0].update(t=59),
        lambda a:a[0].update(floor=0), lambda a:a[0].update(base=4),
        lambda a:a[8].update(mandatory=2), lambda a:a[8].update(surcharge=1),
        lambda a:a[4]['plans'][1].update(digest=digest(b'10 11,12')),
        lambda a:a[3]['plans'][0].update(digest=digest(b'5,6,7,8')),
        lambda a:a[0]['plans'][0].update(path=[2]), lambda a:a[0]['plans'][0].update(path=[0,0]),
        lambda a:a[0]['plans'][1].update(length=47499),
        lambda a:a[0]['plans'][0].update(checks=0), lambda a:a[0]['plans'][0].update(path=[-1]),
    ):
        data = deepcopy(rows)
        change(data)
        reject(lambda:trial(data))
        tests+=1
    expected = dict(study='test',caps=[10000,25000,50000,None],ratio=2,extra=20)
    receipt = dict(digest=good['digest'],plans=good['plans'],labels=good['labels'],reports=good['checks'])
    manifest = dict(**expected,targets={'60':receipt})
    validate_manifest(manifest,expected,{'60':good})
    for patch in (dict(study='changed'),dict(targets={}),dict(targets={'60':dict(receipt,digest='0'*64)}),
                  dict(targets={'60':dict(receipt,labels=1)}),dict(extra=20.0)):
        reject(lambda:validate_manifest(dict(manifest,**patch),expected,{'60':good}))
        tests+=1
    raw = work/'raw.txt'
    text = raw.read_text()
    for new in ('0 61 25000 0 1','0 61 25001 1 0','0 61 25000 1 1','0 62 25000 1 0'):
        raw.write_text(text.replace('0 61 25000 1 0',new,1))
        reject(lambda:trial(rows))
        tests+=1
    print('PASS 240 rows, 246 witnesses and',tests,'rejections')


if __name__=='__main__':
    binary=Path(sys.argv[1]).resolve()
    with TemporaryDirectory(dir=binary.parent) as folder:
        main(binary, Path(folder))
