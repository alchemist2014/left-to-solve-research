"""Build a disposable replay index from the original map and Python replacement paths."""
import argparse
from hashlib import file_digest, sha256
from itertools import chain
import json
from math import inf
from pathlib import Path
import tempfile

from ctp.fast_deadline import Problem, Source, Target
from experiments.deadline_roads import load
from experiments.raw import link_archive


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'experiments' / 'local'
CACHE = DATA / 'shared-audit'
FROZEN = {
    'raw.txt': '1e662844c85f1a592d7b4c20fb31bfa671217f1cc1de7399623a1f310cd34f78',
    'raw.json': 'c270df901f81aae772e54479aa95b29988be76adb099adefcc1bf29004a7c1e9',
    'exported': '608c73da237f60bab08482f8e69c07e4f71d3d26f9422b0060abfc6968806c20',
    'protocol': '0dbb60f8d26a9448ad8ab4d7c25233bb7495983d1ff32d0b13cb341976652db7',
}
SOURCES = ('ctp/fast_deadline.py', 'ctp/mandatory.py', 'ctp/graph.py',
           'experiments/raw.py', 'experiments/deadline_roads.py',
           'experiments/shared_audit/reference.py')


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def snapshot(path):
    """Hash exact bytes without reading a large index into memory."""
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def inputs(export):
    """Pin the protocol and both raw inputs, including site order and orientation."""
    measured = {key: snapshot(DATA / key) for key in ('raw.txt', 'raw.json')}
    measured.update(exported=snapshot(export), protocol=snapshot(ROOT / 'experiments/SHARED.md'))
    require(measured == FROZEN, 'changed study input or protocol')
    return {**measured, 'sources': {f: snapshot(ROOT / f) for f in SOURCES}}


def _line(*values):
    return ' '.join(map(str, values)) + '\n'


def positions(roads, raw, e):
    """Trace stored chain order using raw incidences and both permission bits."""
    u, v, length = roads.net.graph.edges[e]
    x = roads.vertices[u]
    result = []
    for i in roads.chains[e]:
        a, b = raw.u[i], raw.v[i]
        along, back = raw.fwd[i], raw.rev[i]
        if b == x:
            a, b, along, back = b, a, back, along
        require(a == x and b != x, 'broken physical chain')
        result.append((i, raw.cm[i], along + 2*back))
        x = b
    require(x == roads.vertices[v] and sum(d for _, d, _ in result) == length,
            'chain endpoint or length changed')
    return result


def _tails(steps, bit):
    if any(not flags & bit for _, _, flags in steps):
        return ()
    offsets, offset = [], 0
    for _, cm, flags in steps:
        offsets.append(offset)
        if flags != 3:
            break
        offset += cm
    return tuple(offsets)


def _map(roads, raw, writer):
    n, m = len(roads.vertices), len(roads.chains)
    digest = sha256()
    def append(*fields):
        digest.update(_line(*fields).encode('ascii'))

    writer.write(_line(n, m, len(roads.sites), len(raw.u)))
    append(n, m, len(roads.sites), raw.n, len(raw.u))
    for key, x in roads.sites.items():
        writer.write(_line(key, x))
        append(key, x, roads.vertices[x])

    directions = 0
    for e, (u, v, w) in enumerate(roads.net.graph.edges):
        steps = positions(roads, raw, e)
        writer.write(_line(u, v, len(steps), *chain.from_iterable(steps)))
        go, back = _tails(steps, 1), _tails(steps[::-1], 2)
        directions += bool(go) + bool(back)
        append(u, v, w, len(steps), len(go), len(back), *roads.chains[e], *go, *back)
    return digest.hexdigest(), directions


def _finite(value):
    return -1 if value == inf else value


def _target(writer, roads, trees, key):
    sites = roads.sites
    target = Target(roads.net, sites[key], sites.values(), roads=roads, scales=())
    writer.write(_line(key))
    for row in zip(target.d, target.edge, map(_finite, target.local), strict=True):
        writer.write(_line(*row))

    mandatory, changes = 0, 0
    for s, source in trees.items():
        if s == key:
            continue
        problem = Problem(target, source)
        require(problem.D == source.d[target.t] > 0, 'disagreeing clear distances')
        relevant = [(e, _finite(gap)) for e, gap in problem.delta.items() if gap]
        writer.write(_line(s, len(relevant), *chain.from_iterable(relevant)))
        changes += len(relevant)
        mandatory += problem.mandatory
    return mandatory, changes


def _thresholds(roads, writer, verbose):
    trees = {}
    for k, u in roads.sites.items():
        tree = trees[k] = Source(roads.net, u, compact=True)
        writer.write(_line(k, *tree.d))
    compulsory, changed = 0, 0
    for i, k in enumerate(roads.sites, 1):
        mandatory, changes = _target(writer, roads, trees, k)
        compulsory += mandatory
        changed += changes
        if verbose:
            print(i, k, mandatory, changes, flush=True)
    return compulsory, changed


def build(raw_file, sites, index, *, export=None, verbose=False):
    """Create the index atomically. Only the site mapping is read from metadata."""
    roads = load(raw_file, sites)
    summary = roads.describe()
    raw = link_archive(raw_file)
    with tempfile.TemporaryDirectory(dir=index.parent) as directory:
        pending = Path(directory) / 'pending'
        with pending.open('w', encoding='ascii', newline='\n') as writer:
            measured, directions = _map(roads, raw, writer)
            require(export is None or export == measured, 'contracted export mismatch')
            del raw
            mandatory, changes = _thresholds(roads, writer, verbose)
        require(snapshot(raw_file) == summary['raw_sha256'], 'changed raw file')
        pending.replace(index)
    return dict(index=snapshot(index), exported=measured, sites=sorted(sites),
                chains=summary, pairs=len(sites)*(len(sites)-1), directions=directions,
                mandatory_steps=mandatory, changed_edges=changes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--map', type=Path, required=True)
    parser.add_argument('--cache', type=Path, default=CACHE)
    args = parser.parse_args()
    fixed = inputs(args.map)
    sites = {int(k): v for k, v in json.loads((DATA / 'raw.json').read_bytes())['sites'].items()}
    require(len(sites) == len(set(sites.values())) == 61, 'wrong terminal panel')
    args.cache.mkdir(parents=True, exist_ok=True)
    info = build(DATA / 'raw.txt', sites, args.cache / 'index.txt',
                 export=fixed['exported'], verbose=True)
    require(inputs(args.map) == fixed, 'changed inputs during build')
    info['inputs'] = fixed
    (args.cache / 'index.json').write_text(json.dumps(info, sort_keys=True, indent=2) + '\n')
    print(json.dumps(info, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
