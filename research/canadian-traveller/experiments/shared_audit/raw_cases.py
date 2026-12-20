"""Tiny physical test worlds. No dependency on production search or cover code."""
from collections import Counter
from itertools import chain, groupby, permutations
import json
from math import inf
import random
import subprocess
from tempfile import TemporaryFile

from .reference import build, require
from .verify import encode_clause


def line(*fields):
    return ' '.join(map(str, fields)) + '\n'


def mask(ids):
    return sum(1 << q for q in ids)


def subsets(items):
    for bits in range(1 << len(items)):
        yield tuple(x for i, x in enumerate(items) if bits >> i & 1)


class Case:
    """Declare retained corridors and build the underlying ID-labelled graph."""
    def __init__(self, n, sites, links, seed=7943):
        self.n = n
        self.sites = {37+19*i: v for i, v in enumerate(sites)}
        self.rows, paths = [], []
        x = n
        for u, v, steps in links:
            walk = [u, *range(x, x+len(steps)-1), v]
            x += len(steps)-1
            ids = []
            for a, b, step in zip(walk, walk[1:], steps):
                cost, perm = (step, 3) if type(step) is int else step
                ids.append(len(self.rows))
                self.rows.append((a, b, cost, perm & 1, perm >> 1))
            paths.append((min(u, v), max(u, v), ids if u < v else ids[::-1]))
        # Unused leaf IDs force nonconsecutive raw IDs and extra failure worlds.
        self.rows.extend([(0, x, 3, 1, 1), (0, x+1, 4, 1, 0)])
        self.vertices = x+2
        remap = self._shuffle(random.Random(seed))
        self.chains = sorted((u, v, tuple(remap[q] for q in ids)) for u, v, ids in paths)
        self.link = {q: e for e, (_, _, ids) in enumerate(self.chains) for q in ids}
        self.arcs, self.arc_at = [], {}
        self.neighbors = [[] for _ in range(self.vertices)]
        for q, (u, v, cost, fwd, rev) in enumerate(self.rows):
            if fwd:
                self.neighbors[u].append((v, cost, q))
            if rev:
                self.neighbors[v].append((u, cost, q))

    def _shuffle(self, rng):
        remap = list(range(len(self.rows)))
        rng.shuffle(remap)
        for q, (u, v, cm, fwd, rev) in enumerate(self.rows.copy()):
            if rng.getrandbits(1):
                u, v, fwd, rev = v, u, rev, fwd
            self.rows[remap[q]] = u, v, cm, fwd, rev
        return remap

    def _turns(self, u, ids):
        turns = []
        start = u
        distance, reversible = 0, True
        for q in ids:
            a, b, cm, fwd, rev = self.rows[q]
            require(u in (a, b), 'invalid test corridor')
            if not (fwd if u == a else rev):
                return []
            if reversible:
                turns.append(distance)
            distance += cm
            reversible &= bool(fwd and rev)
            u = b if u == a else a
        self.arc_at[self.link[ids[0]], start] = len(self.arcs)
        self.arcs.append(ids)
        return turns

    def export(self, directory):
        raw = directory/'raw.txt'
        raw.write_text(line(self.vertices, len(self.rows)) + ''.join(line(*r) for r in self.rows))
        # The study service requires 61 terminal slots. Others are isolated,
        # and the only pairs requested are the actual sites of this fixture.
        padding = 61-len(self.sites)
        records = [line(self.n+padding, len(self.chains), 61, self.vertices+padding,
                        len(self.rows))]
        records.extend(line(k, v, v) for k, v in self.sites.items())
        records.extend(line(1000+i, self.n+i, self.vertices+i) for i in range(padding))
        for u, v, ids in self.chains:
            f, b = self._turns(u, ids), self._turns(v, ids[::-1])
            cost = sum(self.rows[q][2] for q in ids)
            records.append(line(u, v, cost, len(ids), len(f), len(b), *ids, *f, *b))
        (directory/'service.txt').write_text(''.join(records))
        build(raw, self.sites, directory/'index.txt')

    def distances(self, deleted):
        """All ordered shortest distances by raw Floyd-Warshall."""
        vertices = range(self.vertices)
        dist = [[inf]*self.vertices for _ in vertices]
        for u in vertices:
            dist[u][u] = 0
            for v, cost, q in self.neighbors[u]:
                if q not in deleted:
                    dist[u][v] = min(dist[u][v], cost)
        for via in vertices:
            for i in vertices:
                for j in vertices:
                    dist[i][j] = min(dist[i][j], dist[i][via] + dist[via][j])
        return dist

    def routes(self, s, t):
        """Enumerate paths using only original incidence, flags and lengths."""
        def visit(u, seen, prefix, steps):
            if u == t:
                yield prefix, steps
                return
            for v, cost, q in self.neighbors[u]:
                if v not in seen:
                    yield from visit(v, seen | {v}, prefix+cost, steps+[(q, u, prefix)])
        yield from visit(s, {s}, 0, [])

    def truth(self):
        base = self.distances(set())
        worlds = [self.distances({q}) for q in range(len(self.rows))]
        omitted = [self.distances(ids) for _, _, ids in self.chains]
        answers = {}
        for s, t in permutations(self.sites, 2):
            u, v = self.sites[s], self.sites[t]
            direct = base[u][v]
            require(direct < inf, 'disconnected test pair')
            # A reported failure allows one response omitting its entire chain.
            for q, e in self.link.items():
                require(worlds[q][u][v] == omitted[e][u][v], 'ambiguous grouped response')
            candidates = {}
            for cost, steps in self.routes(u, v):
                if cost > 2*direct:
                    continue
                need = 0
                for q, tail, elapsed in steps:
                    damaged = worlds[q]
                    if damaged[u][v] == inf:
                        continue  # world dropped only for this ordered pair
                    if elapsed + damaged[tail][v] > 2*damaged[u][v]:
                        need |= 1 << q
                path = tuple(e for e, _ in groupby(self.link[q] for q, _, _ in steps))
                candidates[cost, path] = need
            answers[s, t] = direct, candidates
        return answers

    def reports(self, cap):
        offered = []
        for e, (_, _, ids) in enumerate(self.chains):
            for i in range(len(ids)):
                cm = 0
                for j in range(i, len(ids)):
                    cm += self.rows[ids[j]][2]
                    if cap == -1 or cm <= cap or i == j:
                        offered.append((e, i, j-i+1))
        require(len(offered) <= 14, 'fixture too large for raw enumeration')
        for bought in subsets(offered):
            covered = 0
            for e, i, size in bought:
                covered |= mask(self.chains[e][2][i:i+size])
            yield bought, covered


def _service(case, directory, binary, truth):
    commands = []
    tests = {}
    for known in subsets(sorted(case.link)):
        paid = mask(known)
        commands.append(line('P', len(known), *known))
        tests[paid] = {}
        for (s, t), (_, alternatives) in truth.items():
            valid = {key for key, needed in alternatives.items() if not (needed & ~paid)}
            best = min((cost for cost, _ in valid), default=-1)
            tests[paid][s, t] = (best, valid)
            commands.extend(line(op, s, t) for op in ('F', 'C', 'R'))
    proc = subprocess.run([binary, directory/'service.txt'], input=''.join(commands),
                          text=True, capture_output=True, timeout=60)
    require(proc.returncode == 0, proc.stderr)
    responses = proc.stdout.splitlines()
    require(len(commands) == len(responses), 'incomplete service response')
    return tests, map(json.loads, responses)


def _conflict(case, cut, s, t, paid, masks, cuts):
    require(cut[:2] == [s, t], 'conflict identifies wrong trip')
    request = encode_clause(cut, case.sites)
    marked = [mask(case.arcs[a][-q:]) for a, q in cut[2]]
    require(all(z & ~paid for z in marked), 'failed plan already hits a clause')
    if request not in cuts:
        for feasible in masks:
            require(any((z & ~feasible) == 0 for z in marked), 'valid list cut off')
        cuts.add(request)


def _compare_oracle(case, directory, binary, truth):
    tests, responses = _service(case, directory, binary, truth)
    masks = {p: [m for m in tests if tests[m][p][0] > 0] for p in truth}
    cuts, replies, feasible = set(), {}, set()
    for paid, triples in tests.items():
        require(next(responses) == paid.bit_count(), 'wrong paid count')
        rows = []
        if all(best > 0 for best, _ in triples.values()):
            feasible.add(paid)
        for (s, t), (best, valid) in triples.items():
            direct, cost, path = next(responses)
            require(direct == truth[s, t][0] and cost == best, 'fixed-list optimum mismatch')
            require((cost, tuple(path)) in valid if cost > 0 else not path, 'invalid witness')
            rows.append(line('F', s, t, direct, cost, len(path), *path))
            for _ in range(2):
                cut = next(responses)
                if cost < 0:
                    _conflict(case, cut, s, t, paid, masks[s, t], cuts)
                else:
                    require(cut == [], 'feasible list rejected')
        replies[paid] = ''.join(rows)
    return replies, feasible, cuts


def compare(case, directory, service, replay):
    """Replay every subset, including distinct lists with the same coverage."""
    case.export(directory)
    truth = case.truth()
    replies, feasible, cuts = _compare_oracle(case, directory, service, truth)
    counts = Counter(networks=1, physical_worlds=len(case.rows),
                     fixed_coverages=len(replies), unique_clauses=len(cuts))
    minima = []
    with TemporaryFile(mode='w+') as stream:
        stream.writelines(sorted(cuts))
        for cap in (0, 10000, 25000, 50000, -1):
            best = inf
            for bought, paid in case.reports(cap):
                stream.write(line('P', cap, len(bought), *chain.from_iterable(bought)))
                stream.write(replies[paid])
                counts['lists'] += 1
                if paid in feasible:
                    best = min(best, len(bought))
            require(best != inf, 'no universal list')
            minima.append(best)
        stream.seek(0)
        proc = subprocess.run([replay, directory/'index.txt'], stdin=stream, text=True,
                              capture_output=True, timeout=60)
    require(proc.returncode == 0, proc.stderr)
    stats = json.loads(proc.stdout)
    require(stats['trips'] == counts['lists']*len(truth) and stats['clauses'] == len(cuts),
            'incomplete replay')
    counts.update(trip_lists=stats['trips'], rejected=stats['failed'])
    return minima, counts
