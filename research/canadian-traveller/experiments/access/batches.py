"""Price lists of simultaneous questions, each later list informed by the last.

One or two disabled chains suffice to model every outcome of up to two
segment closures. Batches describe the all-clear branch. On seeing one
disabled chain, ask all still-needed questions in the next batch if any.
The algorithms are for offline study and can require exponential time.
"""

from itertools import combinations

from experiments.shared_audit.reference import require
from .adaptive import followups, _last_steps, _component
from .model import affected


def _weight(w, ids):
    return sum(w[i] for i in ids)


def score(weights, singles, doubles, batches):
    """Charge even the questions sent simultaneously with a decisive one."""
    need = followups(weights, singles, doubles)
    require(
        isinstance(batches, (tuple, list)) and 1 <= len(batches) <= 4, "need one to four rounds"
    )
    prefix = set()
    highest = 0
    for j, batch in enumerate(batches, 1):
        require(isinstance(batch, (tuple, list)), "a batch must be a sequence")
        for e in batch:
            require(type(e) is int and e in weights and e not in prefix, "invalid order")
            prefix.add(e)
        cost = _weight(weights, prefix)
        for e in batch:
            extra = _weight(weights, need[e] - prefix)
            require(j < len(batches) or extra == 0, "late discovery needs further answers")
            highest = max(highest, cost + extra)
    require(
        singles.keys() <= prefix and all(e in prefix or f in prefix for e, f in doubles),
        "clear case ambiguous",
    )
    return highest


def _all_choices(group, adj):
    for n in range(len(group) + 1):
        for choice in combinations(sorted(group), n):
            if all(f not in adj[e] for e, f in combinations(choice, 2)):
                yield frozenset(choice)


def _reverse(w, need, skipped, r, goal):
    """Postpone each eligible check to this batch before trying earlier ones."""
    remaining = set(w) - skipped
    slots = []
    for j in range(r, 0, -1):
        used = _weight(w, remaining)
        if used > goal:
            return None
        eligible = [
            v
            for v in sorted(remaining)
            if _weight(w, need[v] - remaining) <= (0 if j == r else goal - used)
        ]
        remaining.difference_update(eligible)
        slots.append(eligible)
    return None if remaining else slots[::-1]


def _best_tail(w, need, choices, r, low):
    def attempt(value):
        for tail in choices:
            batches = _reverse(w, need, tail, r, value)
            if batches is not None:
                return batches
        return None

    high = sum(w.values())
    while low < high:
        middle = (low + high) // 2
        if attempt(middle) is None:
            low = middle + 1
        else:
            high = middle
    witness = attempt(low)
    require(witness is not None, "no bounded schedule found")
    return low, witness


def _components(w, h):
    """Possible untouched sets and the penultimate prefix on each component."""
    remaining = set(h)
    alpha = 0
    options = []
    while remaining:
        group = _component(remaining, h)
        remaining -= group
        require(len(group) <= 20, "component too large for enumeration")
        local = []
        for skip in _all_choices(group, h):
            prefix = frozenset().union(*(h[v] for v in skip))
            extras = {v: _weight(w, h[v] - prefix) for v in sorted(prefix)}
            local.append((_weight(w, skip), skip, prefix, extras))
        best = max(x[0] for x in local)
        alpha += best
        options.append([(best - a, b, c, d) for a, b, c, d in local])
    return alpha, options


def _fit(w, h, alpha, options, price, rounds):
    # For two batches, the penultimate prefix is the first one. With three
    # batches, guess the largest possible followup cost from the second.
    deficit = price - sum(w.values()) + alpha
    if deficit < 0:
        return None
    thresholds = {0}
    if rounds == 3:
        for component in options:
            for d, _, _, extra in component:
                if d <= deficit:
                    thresholds.update(extra.values())

    for cap in sorted(thresholds):
        # (missed independent weight, second prefix, maximum first followup)
        # maps to minimum first prefix weight and the selections attaining it.
        table = {(0, 0, 0): (0, ())}
        for component in options:
            local = []
            for index, (d, _, prefix, extra) in enumerate(component):
                if d > deficit:
                    continue
                first = prefix if rounds == 2 else {v for v in prefix if extra[v] > cap}
                second = 0 if rounds == 2 else _weight(w, prefix)
                maximum = max((_weight(w, h[v] - first) for v in first), default=0)
                local.append((d, second, maximum, _weight(w, first), index))
            newer = {}
            for (loss, p, m), (cost, seq) in table.items():
                for d, q, extra, count, i in local:
                    if loss + d > deficit or p + q + cap > price:
                        continue
                    bound = max(m, extra)
                    total = cost + count
                    if total + bound > price:
                        continue
                    key = loss + d, p + q, bound
                    if key not in newer or total < newer[key][0]:
                        newer[key] = total, seq + (i,)
            table = newer
            if not table:
                break
        if table:
            _, seq = min(table.values())
            unused = set()
            for component, i in zip(options, seq, strict=True):
                unused.update(component[i][1])
            witness = _reverse(w, h, unused, rounds, price)
            require(witness is not None, "component solution failed replay")
            return witness
    return None


def _projected(weights, h, rounds):
    w = {v: weights[v] for v in sorted(h)}
    saved, seeds = _last_steps(w, h)
    low = sum(w.values()) - saved
    if rounds == 4:
        # Try a family of schedules. Compare with a lower bound that allows
        # unlimited rounds. A gap would leave the optimum open.
        _, batches = _best_tail(w, h, seeds, rounds, low)
        return low, batches
    alpha, options = _components(w, h)
    # The two-batch check has one less table dimension. For three batches
    # stay close to the lower bound to limit the allowable total deficit.
    high = sum(w.values())
    if rounds == 3:
        step = 0
        while low + step < high:
            witness = _fit(w, h, alpha, options, low + step, rounds)
            if witness is not None:
                high = low + step
                break
            step = max(1, step * 2)

    while low < high:
        middle = (low + high) // 2
        if _fit(w, h, alpha, options, middle, rounds) is None:
            low = middle + 1
        else:
            high = middle
    found = _fit(w, h, alpha, options, low, rounds)
    require(found is not None, "missing projected schedule")
    return low, found


def plan(weights, singles, doubles, rounds):
    """Return a rigorous lower bound and a full schedule.

    Compare the bound with score() to decide optimality. For up to eight
    relevant chains we try every possible untouched independent set. On
    larger graphs, a projection supplies the bound. Forced chains are
    restored in the first batch and all responses must be priced again.
    """
    require(type(rounds) is int and 1 <= rounds <= 4, "need one to four rounds")
    after = followups(weights, singles, doubles)
    w = {e: weights[e] for e in sorted(affected(singles, doubles))}
    if rounds == 1:
        return sum(w.values()), [list(w)]
    forced = set(singles)
    base = _weight(w, forced)
    if len(w) <= 8:
        choices = list(_all_choices(set(w) - forced, after))
        return _best_tail(w, after, choices, rounds, base)

    h = {e: after[e] - forced for e in w if e not in forced and after[e] - forced}
    if h:
        amount, batches = _projected(w, h, rounds)
    else:
        amount, batches = 0, [[] for _ in range(rounds)]
    batches[0] = sorted(forced.union(batches[0]))
    actual = score(w, singles, doubles, batches)
    lower = base + amount
    require(actual >= lower, "negative projection gap")
    return lower, batches
