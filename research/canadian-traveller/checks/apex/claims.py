"""Deterministic implications of the upper bound on an exact trial history."""
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as F

from .oracle import B, label_test, mass


def dyadic(x):
    n = 1
    while n * 2 <= x:
        n *= 2
    return n


def last_cut(size, end, parent, low, Q, weight):
    """Last cut satisfying the pilot comparison at c=1/100.

    low[f] = (position of y_f, Z - r_f) for eligible representatives below Z.
    Between consecutive differences the greatest tested v is the right endpoint.
    """
    for cut in range(size, -1, -1):
        inside = {g for g, h in parent.items() if end[h] < cut}
        values = [v for pos, v in low.values() if pos < cut]
        if all(100*n < len(inside) or n*v*v*weight <= 2*Q
               for n, v in enumerate(sorted(values, reverse=True), 1)):
            return cut, inside
    raise AssertionError('the initial cut must be admissible')


class Audit:
    """Observe the completed trials with access to the hidden world."""

    def __init__(self, case, bucket, stats):
        self.case = case
        self.b = bucket
        self.stats = stats
        self.p = bucket.prices
        self.Q = case.Q
        pos = {x: i for i, x in enumerate(bucket.order)}
        self.pos = pos
        self.target = case.witness in bucket.members
        self.end = {f: max(map(pos.get, case.tree.desc[f])) for f in case.closed}
        self.start = {f: min(map(pos.get, case.tree.desc[f])) for f in case.closed}
        for f in case.closed:
            assert self.end[f] - self.start[f] + 1 == len(case.tree.desc[f])
        self.r = {f: self.p[y] for f, y in case.best.items() if y in bucket.members}
        self.y = {f: pos[case.best[f]] for f in self.r}
        self.eligible = {f for f in self.r if not self.target or self.end[f] < pos[case.witness]}
        self.history = [t for t in bucket.trials if t.f is not None]
        self.time = {t.f: i for i, t in enumerate(self.history)}
        self.omitted = self.eligible - self.time.keys()

    def run(self):
        hist, pos, stats, b = self.history, self.pos, self.stats, self.b
        assert self.target == (b.trials[-1].f is None)
        assert len(self.time) == len(hist)
        assert len({t.owner for t in hist}) == len(hist)
        stats['omitted'] += len(self.omitted)
        stats['main_buckets'] += 1
        stats['pilot_buckets'] += b.z is not None
        stats['earlier_buckets'] += not self.target
        gap = 0
        for i, t in enumerate(b.trials):
            assert self.p[t.x] <= t.final
            stats['marker_blocks'] += t.blocker is not None
            if t.blocker is not None:
                marker = hist[self.time[t.blocker]]
                assert pos[t.x] < pos[marker.x]
                stats['marker_in_larger_exclusion'] += any(
                    self.time[t.blocker] < self.time[f] < i
                    for f in self.case.tree.anc[t.blocker] if f in self.time)
            if t.f is None:
                continue
            assert self.r[t.owner] == t.m <= self.r[t.f] <= self.p[t.x]
            assert t.owner == t.f or t.f in self.case.tree.anc[t.owner]
            stats['different_owner'] += t.owner != t.f
            stats['past_epoch_one'] += t.epoch > 1
            if t.f in self.eligible:
                gap += max(0, t.q-self.r[t.f])
        if self.target:
            self.right_failures()
        if b.z is not None:
            self.pilot()
        if gap:
            self.assignments(gap)

    def right_failures(self):
        case, stats, hist = self.case, self.stats, self.history
        w = case.witness
        p = self.p[w]
        bounds = sorted({0, len(self.pos), *self.start.values(),
                         *(end+1 for end in self.end.values())})
        assert len(bounds) <= 2*len(case.closed)+2
        assert len({bisect_right(bounds, self.pos[t.x]) for t in hist}) == len(hist)
        right = [(i, t) for i, t in enumerate(hist) if t.f not in self.eligible]
        if not right:
            return
        stats['right_failures'] += len(right)
        s0 = sum((r-p)**2 for r in self.r.values())
        groups = defaultdict(list)
        for i, t in right:
            x, n = self.p[t.x], t.epoch
            assert self.pos[t.x] > self.pos[w] and t.q <= x < p
            assert mass(hist[:i], p) <= s0
            d = dyadic(1 + F(mass(hist[:i], x), self.Q))
            ell = dyadic(1 + (p-t.q)*self.Q)
            assert (d-1)*self.Q <= 2*mass(hist[:i], t.q) + 2*case.K*(x-t.q)**2
            if n > 1:
                prior = hist[n//2-1:n-1]
                assert sum(u.m-p for u in prior)**2 <= len(prior)*s0
            groups[n, d, ell].append(i)
        for (_, d, ell), indices in groups.items():
            terminal = hist[indices[-1]]
            for i in indices[:-1]:
                t = hist[i]
                if self.pos[t.x] < self.pos[terminal.x]:
                    assert not label_test(t.label, 1+s0/self.Q, 2*ell)
                    stats['terminal_left'] += 1
                elif label_test(t.label, 2*d, 2*ell):
                    for later in hist[i+1:indices[-1]+1]:
                        assert self.pos[later.x] < self.pos[t.x] and later.q > t.final
                    stats['terminal_marked_right'] += 1

    def candidates(self, z, width):
        qualifying = {f for f in self.eligible if self.r[f] <= z}
        parent = {}
        for g in self.eligible:
            if self.r[g] >= z-width:
                for h in self.case.tree.anc[g]:
                    if h in qualifying:
                        parent[g] = h
                        break
        return parent

    def pilot(self):
        b, stats, hist = self.b, self.stats, self.history
        z = b.z
        paid = []
        for t in hist:
            if self.p[t.x] > t.cutoff:
                assert t.ordinary < self.p[t.x] <= z
                assert self.p[t.x] - t.ordinary <= b.width
                cap = min(b.width, max(0, z-self.r[t.f]))
                if self.p[t.x]-self.r[t.f] > cap:
                    assert self.p[t.x]-t.ordinary <= cap
                paid.append(t)
        assert all(self.pos[x.x] < self.pos[y.x] for x, y in zip(paid, paid[1:]))
        stats['paid_failures'] += len(paid)
        if self.target and (d := z-self.p[self.case.witness]) > 0:
            upper = sum(value > z-d/2 for value in self.r.values())
            low = sum(self.r[t.f] <= z-d/2 for t in paid)
            assert low <= 1 + upper + min(self.case.K, 8*self.Q/(b.weight*d*d))
        if not any(t.veto for t in b.trials):
            # A queried candidate with a preceding qualifying ancestor forces a veto.
            for t in hist:
                for h in self.case.tree.anc[t.f]:
                    if (h in self.eligible and self.r[h] <= z and self.r[t.f] >= z-b.width
                            and self.y[h] < self.start[t.f]):
                        raise AssertionError('unvetoed query')
            return
        parent = self.candidates(z, b.width)
        low = {f: (self.y[f], z-self.r[f]) for f in self.eligible if self.r[f] < z}
        cut, inside = last_cut(len(self.pos), self.end, parent, low, self.Q, b.weight)
        n = len(inside)
        exceptional = 0
        for i, t in enumerate(b.trials):
            if t.veto:
                stats['vetoes'] += 1
                assert t.veto <= {z-u.m for u in hist[:i]}
                if not t.veto & {v for _, v in low.values()}:
                    assert self.target and all(any(z-u.m == v and u.owner not in self.eligible
                                                   for u in hist[:i]) for v in t.veto)
                    stats['veto_only_from_right'] += 1
            g = t.f
            if g not in parent or self.y[parent[g]] >= self.start[g]:
                continue
            assert t.veto and t.m < z and t.first <= self.y[parent[g]]
            if g not in inside:
                continue
            exceptional += 1
            for v in t.veto:
                before = [u for u in hist[:i] if self.pos[u.x] < t.first
                          and u.m <= z-v]
                assert all(self.end[u.f] < self.start[g] and u.owner in self.eligible
                           for u in before)
                middle = sum(z-v < u.m <= z for u in hist[:i])
                count = sum(y < cut and d >= v for y, d in low.values())
                assert middle < len(before) <= count and 100*count < n
                assert len(before)*v*v*b.weight > 2*self.Q
        assert 100*exceptional <= 2*n+100
        stats['interior_veto'] += exceptional

    def assignments(self, gap):
        """Integrate exactly over the dummy threshold, separate from the pilot."""
        hist, stats, tree = self.history, self.stats, self.case.tree
        knots = sorted(set(self.r.values()) | {t.q for t in hist})
        integrated = 0
        for z, nxt in zip(knots, knots[1:]):
            ranks = defaultdict(list)
            for end, trial in enumerate(hist):
                f = trial.f
                if f not in self.eligible or not self.r[f] <= z < trial.q:
                    continue
                integrated += nxt-z
                first = next(i for i, t in enumerate(hist[:end+1])
                             if t.x in tree.desc[f] and self.pos[t.x] < self.y[f] and z < t.q)
                crossing = hist[first]
                g = crossing.blocker
                assert g in self.eligible and f in tree.anc[g]
                marker = hist[self.time[g]]
                assert self.pos[crossing.x] < self.pos[marker.x] < self.y[f]
                assert marker.q <= z < crossing.q
                j = 0
                while (crossing.q - marker.q)*self.Q > 2**j:
                    j += 1
                past = mass(hist[:first], crossing.q)
                assert label_test(marker.label, 1+F(past, self.Q), 2**max(0, j-1))
                # Every qualifying ancestor above this assignment must retain
                # the child containing it in the recursive counting argument.
                for h in tree.anc[f]:
                    if h in self.eligible and self.r[h] <= z:
                        assert self.y[h] > self.end[f]
                # On [z, nxt), every representative of price m <= z can
                # contribute, including m=z as soon as the threshold moves.
                # The largest v at fixed count is approached at nxt - m.
                before = {l for l in self.eligible if self.y[l] < self.y[g] and self.r[l] <= z}
                assert all(l in self.omitted or self.time[l] < first for l in before)
                for m in {self.r[l] for l in before}:
                    count = sum(self.r[l] <= m for l in before)
                    v = nxt-m
                    assert past >= v*v*(count-len(self.omitted))
                    stats['prefix_mass_limits'] += 1
                    stats['left_endpoint_ties'] += m == z
                ranks[g, j].append(f)
                stats['assignments'] += 1
                stats['first_before_charge'] += first < end
                stats['different_threshold'] += self.b.z is not None and self.b.z != z
            for (g, j), chain in ranks.items():
                assert all(v in tree.anc[u] for u, v in zip(chain, chain[1:]))
                stats['higher_rank'] += len(chain)-1
                stats['max_rank'] = max(stats['max_rank'], len(chain))
                stats['max_scale'] = max(stats['max_scale'], j)
                for rank, f in enumerate(chain, 1):
                    self.assignment_bound(z, nxt, g, j, rank, f)
        assert integrated == gap

    def assignment_bound(self, z, nxt, g, j, rank, f):
        width = F(100*(rank+1)**2 * 2**j, self.Q)
        # The tested finite widths keep every candidate eligible throughout
        # this interval. Otherwise its upper price cut would need extra knots.
        if min(self.r.values()) < nxt-width:
            raise AssertionError('test range unexpectedly entered the exceptional-width regime')
        parent = self.candidates(z, width)
        assert g in parent
        # Check the first rank-1 qualifying comparisons down from f, including
        # intervening ancestors which did not themselves receive an assignment.
        between = self.case.tree.anc[g]
        comparisons = [h for h in reversed(between[:between.index(f)])
                       if h in self.eligible and self.r[h] <= z]
        assert len(comparisons) >= rank-1
        assert all(self.y[h] > self.end[g] for h in comparisons[:rank-1])
        cut = self.y[g]
        n = sum(self.end[h] < cut for h in parent.values())
        if n <= 200*len(self.omitted):
            self.stats['small_prefix'] += 1
            return
        self.stats['large_prefix'] += 1
        label = self.history[self.time[g]].label
        low = [nxt-self.r[l] for l in self.eligible if self.y[l] < cut and self.r[l] <= z]
        for v in set(low):
            count = sum(d >= v for d in low)
            if 100*count >= n:
                # Clear powers in w_g = (U_g / b_j)^(8/9).
                assert (v*v*count/(2*self.Q))**72 * (label/B)**64 * 2**max(0, j-1) <= 1
                self.stats['large_prefix_inequalities'] += 1


def check_simple(case, trace, stats):
    """Check the within-tier order, right failures, and overprice charges."""
    if trace.mode == 'dfs':
        tier = [0]*len(case.prices)
    else:
        spread = max(case.raw)-1
        n = 1
        while n*n < case.K*spread:
            n += 1
        tier = [min(n-1, (p-1)*n // spread) for p in case.raw]
    for b in trace.buckets:
        pos = {x: i for i, x in enumerate(b.order)}
        last, right = {}, set()
        for i, t in enumerate(b.trials):
            j = tier[t.x]
            assert pos[t.x] > last.get(j, -1)
            last[j] = pos[t.x]
            if t.f is None:
                continue
            if case.witness in b.members and pos[t.x] > pos[case.witness]:
                assert j < tier[case.witness] and j not in right
                right.add(j)
                stats['tier_right_failures'] += 1
            y = case.best[t.f]
            assert y in b.members and tier[y] <= j
            if tier[y] < j:
                marker = min((s for s in b.trials[:i] if pos[s.x] > pos[t.x]),
                             key=lambda s: pos[s.x])
                assert pos[marker.x] < pos[y] and t.f in case.tree.anc[marker.f]
                stats['tier_overpriced'] += 1


def check(case, trace, stats):
    failures = [t.f for b in trace.buckets for t in b.trials if t.f is not None]
    assert len(set(failures)) == len(failures) < case.K
    assert all(t.f is not None for b in trace.buckets[:-1] for t in b.trials)
    assert trace.buckets[-1].trials[-1].f is None
    if trace.mode != 'main':
        check_simple(case, trace, stats)
        return
    seen = set()
    for b in trace.buckets:
        owners = {t.owner for t in b.trials if t.f is not None}
        assert owners.isdisjoint(seen)
        seen.update(owners)
        Audit(case, b, stats).run()
