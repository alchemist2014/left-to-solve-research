"""Exercise the production implementation on a fully encoded exact trial tape."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

from ctp.apex import navigate
from ctp.graph import Graph
from ctp.sim import World, audit

from .claims import check
from .oracle import Case, Pilot, Plan, Tree, play, shapes


class Tape:
    def __init__(self, draws):
        self.draws = iter(draws)

    def getrandbits(self, width):
        expected, value = next(self.draws)
        assert width == expected and 0 <= value < (1 << width), (width, expected, value)
        return value


def compare_world(case, plan, trace, graph):
    world = World(graph, 0, 1, case.closed)
    tape = Tape(trace.draws)
    navigate(graph, 0, 1, world.attempt, k=case.k, mode=plan.mode,
             bitsource=tape, notes=world.notes)
    assert next(tape.draws, None) is None, trace.draws
    assert world.log == trace.log, (world.log, trace.log)
    assert world.notes == trace.notes, (world.notes, trace.notes)
    cost = audit(graph, 0, 1, case.closed, world.log)
    assert cost == world.length == trace.cost * graph.scale


def run(case, plan, stats, graph=None, *, compare=True):
    trace = play(case, plan)
    if compare:
        compare_world(case, plan, trace, graph or Graph(case.tree.vertices, case.roads))
    check(case, trace, stats)
    stats['walks'] += 1
    stats[trace.mode+'_walks'] += 1
    stats['failures'] += sum(not ok for _, ok in trace.log)
    stats['actions'] += len(trace.log)
    stats['multiple_buckets'] += len(trace.buckets) > 1
    return trace


def repeated_marker(depth, pairs=12):
    """A chain of cheap representatives to the right of a permanent blocker."""
    group = ()
    for _ in range(depth):
        group = ((), group, ())
    tree = Tree((((), ()),)*pairs + (group, ()))
    prices = [16, 22]*pairs + [26+5*i for i in reversed(range(depth))] + [16] + [21]*depth + [43]
    closed = {e for e, (u, _) in enumerate(tree.roads) if u}
    closed.update(tree.paths[x][0] for x in [*range(0, 2*pairs, 2), 2*pairs+depth])
    return Case(tree, prices, closed), Plan(labels=dict.fromkeys(closed, 0))


def right_veto():
    """The unique veto difference comes from after the optimal open witness."""
    tree = Tree(((),)*10 + (((),)*1201,) + ((),)*11)
    prices = [100]*10 + [260, 180] + [268]*1199 + [270] + [105]*10
    closed = set(range(len(tree.roads))) - {tree.paths[10][0], tree.paths[-11][0]}
    return Case(tree, prices, closed), Plan(mode='auto', pilot=Pilot())


def forced(stats, *, compare=True):
    for depth in range(1, 5):
        case, plan = repeated_marker(depth)
        run(case, plan, stats, compare=compare)
    pilot = Pilot(i=2, j=1, ell=2, location=F(1, 8), last=True)
    run(case, Plan(pilot=pilot, labels=plan.labels), stats, compare=compare)
    case, plan = right_veto()
    trace = run(case, plan, stats, compare=compare)
    bucket, = trace.buckets
    t = bucket.trials[20]
    assert case.Q == 11 and t.x == 11 and t.veto == {bucket.z - F(21, 20)}
    # Two members of the same right class in the eighth-trial epoch.
    tree = Tree(((),)*10)
    case = Case(tree, [8]*7 + [F(108, 5), 11, 8], set(range(10)) - {7})
    run(case, Plan(labels={9: 0}), stats, compare=compare)
    # A descendant marker survives learning a larger exclusion. Increasing
    # past mass then switches off the label b/4, but not the smallest label.
    case = Case(Tree(((),)*4 + (((), ()), ())), [4, 4, 4, 10, 7, 4, 4], {0, 1, 2, 4, 6})
    for raw, winner in ((0, 3), (2**16-1, 6)):
        trace = run(case, Plan(labels={6: raw}), stats, compare=compare)
        assert trace.buckets[-1].trials[-1].x == winner


def maps(stats, alphabet, sizes):
    for n in sizes:
        for shape in shapes(n):
            tree = Tree(shape)
            stats['shapes'] += 1
            masks = list(tree.worlds())
            for prices in product(alphabet, repeat=n):
                stats['priced_maps'] += 1
                graph = Graph(tree.vertices, tree.roads_at(prices))
                for closed in masks:
                    case = Case(tree, prices, closed)
                    stats['priced_worlds'] += 1
                    stats['nested_worlds'] += any(
                        h in case.best for g in case.best for h in tree.anc[g])
                    yield case, graph


def single_bucket(stats):
    """All reversal vectors, active-edge label endpoint vectors and pilot states."""
    for case, graph in maps(stats, (1, F(7, 4), F(21, 8)), range(2, 5)):
        assert len(case.buckets(0)) == 1
        orders = range(1 << case.tree.branches)
        for lows in product((False, True), repeat=len(case.best)):
            labels = {g: 0 for g, low in zip(case.best, lows) if low}
            for mask, pilot in product(orders, (None, Pilot())):
                plan = Plan(reversals=(mask,), pilot=pilot, labels=labels)
                run(case, plan, stats, graph)


def shifted(stats):
    """Every reversal pair for two reached buckets, one vector otherwise."""
    for case, graph in maps(stats, (1, 2), range(2, 5)):
        orders = range(1 << case.tree.branches)
        lower = case.buckets(case.M//2)[0][0]
        count = 1 if case.witness in lower else 2
        for reversals in product(orders, repeat=count):
            for pilot in (None, Pilot(i=2, j=1, ell=0, last=True)):
                plan = Plan(mode='auto', shift=case.M//2, reversals=reversals, pilot=pilot)
                trace = run(case, plan, stats, graph)
                assert len(trace.buckets) == count
                if count == 2:
                    stats['changed_order'] += reversals[0] != reversals[1]


def all_shifts(stats):
    for case, graph in maps(stats, (1, F(5, 3), 5), (2, 3)):
        for h, mask in product(range(case.M), range(1 << case.tree.branches)):
            plan = Plan(shift=h, reversals=(mask,)*3, labels=dict.fromkeys(case.closed, 0))
            run(case, plan, stats, graph)


def wrappers(stats):
    tree = Tree(((),)*3 + (((), ((), ((), ()))),))
    orders = range(1 << tree.branches)
    for middle in (F(21, 20), F(21, 20)-F(1, 2**80)):
        prices = (F(11, 10), middle, 1, F(11, 10), 1, middle, 1)
        graph = Graph(tree.vertices, tree.roads_at(prices))
        for closed in tree.worlds():
            case = Case(tree, prices, closed, k=len(tree.roads))
            assert case.K == 11 and case.M == 128
            stats['priced_worlds'] += 1
            for mix, shift in ((102, 0), (103, 0), (103, 8)):
                two = mix == 103 and shift and case.witness not in case.buckets(shift)[0][0]
                for reversals in product(orders, repeat=2 if two else 1):
                    plan = Plan(mode='auto', mixture=mix, shift=shift, reversals=reversals)
                    trace = run(case, plan, stats, graph)
                    assert trace.mode == ('dfs' if mix == 102 else 'tiers')
    # Equality at K*spread=1 and K*spread^3=1. Use a loose public budget.
    for prices in ((8, 9, 8, 9, 8, 9, 8), (2, 3, 2, 3, 2, 3, 2)):
        tree = Tree(((),)*7)
        for closed in tree.worlds():
            case = Case(tree, prices, closed, k=10**40)
            stats['priced_worlds'] += 1
            for mask in (0, 1):
                plan = Plan(mode='auto', reversals=(mask,), mixture=case.M-1)
                trace = run(case, plan, stats)
                assert trace.mode == 'dfs'


def main():
    if not __debug__:
        raise RuntimeError('Run the checks with assertions enabled.')
    out = {}
    for verify in (forced, wrappers, all_shifts, shifted, single_bucket):
        stats = Counter()
        verify(stats)
        out[verify.__name__] = dict(sorted((k, n) for k, n in stats.items() if n))
    out['total_walks'] = sum(d['walks'] for d in out.values())
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
