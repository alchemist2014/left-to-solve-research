"""Compute exact benefits of extra common reports on one frozen plan."""
from collections import Counter, defaultdict
from itertools import combinations

from experiments.shared_audit.reference import require


def offers(events, n):
    """Validate the order, keys and signs of a sparse gain ledger."""
    require(n in (1, 2) and type(events) is list, 'malformed report list')
    rows = {}
    for a in events:
        require(type(a) is list and len(a) == 1 + 3*n and all(type(q) is int for q in a),
                'bad gain event')
        reports = tuple(tuple(a[j:j+3]) for j in range(0, 3*n, 3))
        require(all(min(e,i) >= 0 and width > 0 for e,i,width in reports), 'invalid report')
        require(n == 1 or reports[0] < reports[1], 'unordered report pair')
        key = reports if n == 2 else reports[0]
        require(key not in rows and a[-1] > 0, 'duplicate or nonpositive event')
        rows[key] = a[-1]
    require(list(rows) == sorted(rows), 'unsorted events')
    return rows


def report_totals(ledger):
    """Use Python integers, since summing many legal gains can exceed int64."""
    totals = Counter()
    for _, _, _, one, _ in ledger:
        totals.update(offers([r[:4] for r in one], 1))
    return totals


def pair_gain(one, two, a, b):
    if a[0] == b[0]:
        return two.get((a, b), 0)
    return two.get((a, b), max(one.get(a, 0), one.get(b, 0)))


def aggregate(records):
    """All pairs strictly better than every single are represented here."""
    totals, overlap, joint, same = Counter(), Counter(), Counter(), Counter()
    for one, two in records:
        totals.update(one)
        for a, b in combinations(sorted(one), 2):
            if a[0] != b[0]:
                overlap[a, b] += min(one[a], one[b])
        for (a,b), gain in two.items():
            if a[0] == b[0]:
                same[a,b] += gain
            else:
                excess = gain - max(one.get(a,0), one.get(b,0))
                require(excess > 0, 'non-improving joint event')
                joint[a,b] += excess
    pairs = {(a,b) for a,b in combinations(sorted(totals),2) if a[0] != b[0]} | set(joint)
    scores = {(a,b): totals[a] + totals[b] - overlap[a,b] + joint[a,b] for a,b in pairs}
    scores.update(same)
    single = max(totals.values(), default=0)
    pair = max(scores.values(), default=0)

    def value(a,b):
        return dict(reports=[a,b], total=scores[a,b],
                    singles=[totals[a],totals[b]] if a[0] != b[0] else None,
                    overlap=overlap[a,b] if a[0] != b[0] else None,
                    joint=joint[a,b] if a[0] != b[0] else None,
                    hits=sum(pair_gain(one,two,a,b) > 0 for one,two in records))
    top = sorted(scores, key=lambda x: (-scores[x],x))
    best_same = min(same, key=lambda x: (-same[x],x)) if same else None
    return dict(single=single, pair=pair, overall=max(single,pair),
                optimal_pair_count=sum(g == pair for g in scores.values()) if pair > single else None,
                positive_singles=len(totals), pairs_with_overlap=len(overlap),
                pairs_with_bonus=len(joint), same_pairs=len(same), pairs_scored=len(scores),
                best_same=value(*best_same) if best_same else None,
                leading=[value(*p) for p in top[:10]])


def annotated(row):
    """Normalize a row including the endpoints of each necessary interval."""
    require(type(row) is list and len(row) == 5, 'bad upgrade row')
    s, t, cost, one, two = row
    require(all(type(v) is int for v in (s,t,cost)) and s != t and cost > 0 and
            type(one) is list, 'bad upgrade key')
    seen = set()
    for r in one:
        require(type(r) is list and len(r) == 6 and all(type(v) is int for v in r),
                'invalid range record')
        e, x, n, gain, lo, hi = r
        require(e not in seen and x <= lo <= hi < x+n, 'bad support or repeated chain')
        seen.add(e)
    singles = offers([r[:4] for r in one], 1)
    pairs = offers(two, 2)
    require(all(v < cost for v in singles.values()) and all(v < cost for v in pairs.values()),
            'impossible gain')
    return singles, pairs

def count(prefix, cap):
    """Number of legal contiguous intervals on one retained chain."""
    if cap < 0:
        return len(prefix)*(len(prefix)-1)//2
    amount = end = 0
    for i in range(len(prefix)-1):
        end = max(i+1,end)
        while end+1 < len(prefix) and prefix[end+1]-prefix[i] <= cap:
            end += 1
        amount += end-i
    return amount


def validate(ledger, requests, expected, direct, lengths, cap):
    """Check the trip order, clear costs, physical reports and feasible savings."""
    def valid(report):
        e, i, n = report
        return (0 <= e < len(lengths) and n > 0 and 0 <= i < i+n < len(lengths[e])
                and (n == 1 or cap < 0 or lengths[e][i+n] - lengths[e][i] <= cap))
    for row, pair, cost, d in zip(ledger, requests, expected, direct, strict=True):
        one, two = annotated(row)
        require(tuple(row[:2]) == tuple(pair) and row[2] == cost and d <= cost <= 2*d,
                'marginal price or trip changed')
        require(all(valid(r) and gain <= cost-d for r,gain in one.items())
                and all(valid(a) and valid(b) and gain <= cost-d for (a,b),gain in two.items()),
                'illegal report or gain')


def after(ledger, offer):
    """A physical interval helps exactly if it contains both unpaid endpoints."""
    chain, start, width = offer
    return [cost - sum(g for e,_,_,g,x,y in one if e == chain and start <= x <= y < start+width)
            for _,_,cost,one,_ in ledger]

def best(totals):
    return min(totals, key=lambda r: (-totals[r],r)) if totals else None


def physical(ledger, lengths, cap):
    """Score all intervals for each chain with at least one positive event."""
    totals = report_totals(ledger)
    winner = best(totals)
    groups = defaultdict(lambda: defaultdict(Counter))
    hits = beaten = events = 0
    for _, _, _, one, _ in ledger:
        high = max((r[3] for r in one), default=0)
        for e,i,n,g,x,y in one:
            tally = groups[e][x,y]
            tally['cm'] += g
            tally['n'] += 1
            events += 1
            if (e,i,n) == winner:
                hits += 1
                beaten += int(g < high)
    top = second = physical_events = positive = 0
    ties = []
    for e, rows in groups.items():
        p = lengths[e]
        for start in range(len(p)-1):
            for end in range(start+1,len(p)):
                if cap >= 0 and end > start+1 and p[end]-p[start] > cap:
                    break
                value = frequency = 0
                for (x,y), tally in rows.items():
                    if start <= x and y < end:
                        value += tally['cm']
                        frequency += tally['n']
                target = (e,start,end-start)
                require(value == totals.get(target,value), 'unmatched physical gain')
                if not value:
                    continue
                physical_events += frequency
                positive += 1
                if value > top:
                    second = top
                    top = value
                    ties = []
                if value == top:
                    ties.append(target)
                elif value > second:
                    second = value
    require(top == max(totals.values(), default=0) and (not top or winner in ties),
            'lost optimal interval')
    return dict(winner=winner, saved=top, hits=hits, strictly_beaten=beaten,
                positive=len(totals), events=events, second_distinct=second,
                physical_events=physical_events, positive_physical=positive,
                physical_ties=sorted(ties), before=sum(r[2] for r in ledger))


def pick(ledger):
    records = [annotated(row) for row in ledger]
    record = aggregate(records)
    # The second extension on a chain need not be a representative by
    # itself. Recover its actual single gain from the physical endpoints.
    baseline = sum(row[2] for row in ledger)
    for item in [*record['leading'], record['best_same']]:
        if item and item['singles'] is None:
            item['singles'] = [baseline - sum(after(ledger,r)) for r in item['reports']]
            require(max(item['singles']) <= item['total'], 'single beats its own pair')
    if record['pair'] <= record['single']:
        one = best(report_totals(ledger))
        return record, after(ledger,one) if one else [row[2] for row in ledger]
    first, second = record['leading'][0]['reports']
    prices = [r[2]-pair_gain(one,two,first,second)
              for r,(one,two) in zip(ledger,records,strict=True)]
    require(sum(r[2] for r in ledger)-sum(prices) == record['overall'], 'top pair discrepancy')
    return record, prices
