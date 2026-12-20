"""Compare TTSP history travel with a separately written offline model.

Each run replays just the online decisions using the recorded endpoint tape,
then compares cost, directed motions, private draws, search choices and the
orders, per-test records and summarized history with the independent verifier.
"""

from collections import Counter
from fractions import Fraction as F
import json
from math import inf, ceil
from random import Random

from ctp import adaptive_series as policy
from ctp.sim import audit, replay, World
from .adaptive_series_audit.reference import Persistent
from .series import Draws, forms
from .series_audit.reference import sample
from .series_cases import example, require


def parameters_match(k):
    K = k + 1
    ell = 0
    while 2**ell < 2 * K:
        ell += 1
    scale = max(F(1), F(ell, 16))
    lo, hi = 0, K + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**5 * scale**6 <= K:
            lo = mid
        else:
            hi = mid
    if lo < 2:
        return policy.parameters(k) is None
    cfg = policy.parameters(k)
    return (
        cfg is not None
        and cfg.scale == scale
        and cfg.n == lo
        and cfg.tiers == lo**2
        and cfg.quota == ceil(F(K, lo**2))
        and cfg.rate == 8 * ell
        and 2 ** (cfg.bits - 1) < K**4 <= 2**cfg.bits
        and 2 ** (cfg.grid_bits - 1) < lo**2 <= 2**cfg.grid_bits
    )


class _Tape(Draws):
    def __init__(self, seed, tape):
        super().__init__(seed)
        self.tape = tape

    def getrandbits(self, width):
        if self.tape is None:
            return super().getrandbits(width)
        offset = len(self.draws)
        require(offset < len(self.tape), "exhausted tape")

        expected, word = self.tape[offset]
        require(
            expected == width and type(word) is int and 0 <= word < 1 << width,
            "invalid word",
        )
        self.draws.append((width, word))
        return word

    def check(self):
        if self.tape is not None:
            require(len(self.tape) == len(self.draws), "unused tape")


def replay_one(spec, seed, *, bound=None, settings=None, tape=None):
    root, graph, table = example(spec)
    s, t = root.s, root.t
    hidden = root.w.hidden
    if root.checked(hidden)[0] == inf:
        return None
    k = len(graph.edges) if bound is None else min(bound, len(graph.edges))
    require(len(hidden) <= k, "invalid bound")
    cfg = settings or policy.parameters(k)
    require(cfg is not None, "requires adaptive parameters")
    if settings is None:
        require(parameters_match(k), "parameter discrepancy")

    def journey(g, s, t, attempt, *, bitsource, notes=None):
        if settings is None:
            policy.navigate(
                g,
                s,
                t,
                attempt,
                k=k,
                expression=table,
                bitsource=bitsource,
                notes=notes,
            )
        else:
            policy._execute(
                g, s, t, attempt, table, cfg, k=k, bitsource=bitsource, notes=notes
            )

    world = World(graph, s, t, hidden)
    online = _Tape(seed, tape)
    journey(graph, s, t, world.attempt, bitsource=online, notes=world.notes)
    online.check()
    require(audit(graph, s, t, hidden, world.log) == world.length, "endpoint audit")

    def reread(g, s, t, attempt, *, bitsource):
        words = _Tape(seed, online.draws)
        journey(g, s, t, attempt, bitsource=words)
        words.check()

    replay(graph, s, t, world.log, seed, strategy=reread)
    independent = _Tape(seed, tape)
    verifier = Persistent(root, independent, cfg)
    verifier.finish()
    independent.check()

    msg = (seed, spec, cfg)
    require(
        root.w.log == world.log and world.length == verifier.total, ("motions", msg)
    )
    require(online.draws == independent.draws, ("draws", msg))
    history = [event[2:] for event in world.notes if event[0] == "history"]
    choices = [event[2:5] for event in world.notes if event[0] == "choose"]
    ends = [event[2] for event in world.notes if event[0] == "window"]
    require(verifier.history == history, ("records", msg))
    require(
        len(choices) == len(ends)
        and verifier.choices == [(*c, e) for c, e in zip(choices, ends)],
        ("priorities", msg),
    )
    records = [event[2:] for event in world.notes if event[0] == "record"]
    orders = [
        tuple(table[row].items[0] for row in event[4])
        for event in world.notes
        if event[0] == "search"
    ]
    require(records == verifier.records, ("record tuples", msg))
    require(orders == verifier.orders, ("physical leaf IDs", msg))
    stats = verifier.count
    stats["record tuples"] = len(records)
    stats["leaf orders"] = len(orders)
    for reference, online_key in (
        ("active calls", "invoke"),
        ("inner calls", "inner"),
        ("direct failures", "failed"),
        ("activations", "activate"),
        ("caps", "round"),
        ("overflow", "overflow"),
        ("tail return", "tail_return"),
    ):
        require(
            stats[reference] == sum(event[0] == online_key for event in world.notes),
            (reference, msg),
        )
    stats.update(
        worlds=1,
        cost=world.length,
        draws=len(online.draws),
        decisions=len(history),
        attempts=len(world.log),
    )
    return stats


def controls(rng):
    # These deliberately force early activation and varied return probabilities.
    return policy._Settings(
        rng.choice([2, 3, 4, 6, 12]),
        rng.choice([1, 1, 2, 3]),
        rng.choice([1, 2, 8, 24]),
        rng.choice([8, 12, 16]),
        rng.choice([2, 4, 6]),
        F(rng.choice([16, 17, 32]), 16),
    )


def random_map(rng):
    spec = sample(rng, rng.randint(2, 6))
    root, _, _ = example(spec)
    if root.shortest(root.w.hidden)[0] == inf:
        return ("P", spec, rng.randint(1, 160))
    return spec


def prescribed(rng, i):
    """Structured parallel, persistent, exposed and random families."""
    k = rng.choice([31, 31, 32, 63, 80, 127, 242, 299])
    q = policy.parameters(k).quota
    if i % 5 == 0:
        prefix = ("P", *([-1] * q), *([-2] * rng.randint(1, 5)), rng.randint(12, 50))
        spec = ("P", ("S", prefix, rng.randint(5, 20)), ("S", rng.randint(10, 60), -1))
    elif i % 5 == 1:
        prefix = ("P", *([-1] * q), 2)
        suffix = ("P", *([-2] * q), 3)
        spec = ("P", -1, ("S", ("S", prefix, ("P", -5, 17)), suffix))
    elif i % 5 == 2:
        spec = ("P", *[-rng.randint(3, 100) for _ in range(k - 2)], 102, 102)
    elif i % 5 == 3:
        prefix = ("P", *([-15] * 16), 23, -15)
        spec = ("S", prefix, ("P", -1, 9))
        k = 31

    else:
        spec = random_map(rng)
    root, graph, _ = example(spec)
    k = max(k, len(root.w.hidden))
    extra = max(0, k - len(graph.edges))
    return (("P", spec, *([10**8] * extra)) if extra else spec), k


def suite(group):
    total = Counter()
    if group == "small":
        rng = Random(8715433)
        for size in range(1, 5):
            for spec in forms(size):
                total["assignments"] += 1
                total.update(
                    replay_one(spec, rng.getrandbits(48), settings=controls(rng)) or {}
                )
    elif group == "random":
        for i in range(12000):
            rng = Random(197274547 + i)
            total.update(replay_one(random_map(rng), i, settings=controls(rng)))
    elif group == "prescribed":
        for i in range(8000):
            spec, k = prescribed(Random(8761110 + i), i)
            total.update(replay_one(spec, i, bound=k))
    else:
        raise ValueError(group)
    require(total["decisions"] == total["departures"], "departure count")
    return total


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=["small", "random", "prescribed"])
    print(json.dumps(suite(parser.parse_args().group), indent=2, sort_keys=True))
