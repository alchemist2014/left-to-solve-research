"""Prefix-marker rules checked against exact physical walks and a direct scan."""

from fractions import Fraction as F
from math import isqrt, lcm
from random import Random
from unittest import TestCase

from ctp import cells
from ctp.cell_graph import RoadOrder
from ctp.graph import Graph
from tests.test_cells import ScriptedWalk, Tape, events, star


C_POWER, B_POWER, PILOT_BITS = 4, 4, 80


def params(n):
    length = n.bit_length()
    scale = 1 + F(length - 1, 256)
    rho = 1 + F(length.bit_length() - 1, 256)
    q = 1
    while q**3 < n:
        q += 1
    return q * scale**C_POWER, 1 / (2 * scale**B_POWER * rho), 1 / (16 * rho)


def pilot_bits(n):
    return PILOT_BITS + 2 * (n.bit_length() - 1).bit_length()


def star_script(count, shift, labels):
    """One cap, no reversals or pilots. Labels are right-endpoint numerators."""
    bits = count.bit_length()
    words = [(bits, shift)] + [(1, 0)] * (count + 1)
    for t in range(1, len(labels) + 2):
        if t & (t - 1) == 0:
            words.append((pilot_bits(t), 1))
        if t <= len(labels):
            words.append((8 * bits, labels[t - 1] - 1))
    return words


class PrefixWalks(ScriptedWalk):
    def test_nonbridge_at_block_entry_preserves_clocks_and_source_observations(self):
        # The shortest-tree component includes vertex 3, still at distance
        # 11 from t after the first failure. The full second route costs 21.
        g = Graph(4, [(0, 2, 2), (2, 3, 8), (3, 1, 1), (3, 1, 11), (0, 1, 1)])
        words = [(2, 0), (1, 0), (1, 1), (pilot_bits(1), 1)]
        world = self.walk(g, {2, 4}, words, "prefix", source_closed=(4,))
        self.assertEqual(events(world, "round"), [(11, (0,))])
        self.assertEqual(events(world, "block"), [(1, 1)])
        self.assertEqual(events(world, "failure"), [(2, False, 10)])
        self.assertEqual(events(world, "record"), [])
        self.assertEqual(events(world, "choose")[-1], (1, 0, 0, 1, 1, 21))

    def test_marker_sets_the_reference_but_does_not_restrict_the_actual_choice(self):
        # Trial 8 fails on arm 8. At its marker, 100 passes and 101 fails,
        # but 101 lies in the ordinary tolerance of 100 and is earlier.
        g = star([100] * 7 + [244, 100, 101, 100])
        cap = 100 * F(17, 16) ** 15
        c, b, mu = params(8)
        x = 1 + (144 / cap) ** 2 / c
        midpoint = F(287, 2) / cap
        label_squared = b**2 * c / (8 * x * midpoint**2)
        ticket = isqrt((label_squared * (1 << 64)) // 1)
        u = F(ticket, 1 << 32)
        self.assertLessEqual(u * x, b)
        self.assertTrue(
            u**2 * x * (143 / cap) ** 2 < b**2 * c / 8 < u**2 * x * (144 / cap) ** 2
        )
        self.assertGreater(mu * c * cap / 8, 1)

        words = star_script(11, 15, [1] * 7 + [ticket])
        world = self.walk(g, {*range(12, 19), 20}, words, "prefix")
        self.assertEqual(events(world, "record")[-1], (8, 100 / cap, u))
        self.assertEqual(
            events(world, "choose")[-1], (8, 9, 9, 100 / cap, 101 / cap, 101)
        )
        self.assertEqual([row[2] for row in events(world, "choose")], [*range(7), 8, 9])

        # Change only the final U label. The smallest label blocks every
        # later reference, forcing the 244 arm before the marker.
        strong = star_script(11, 15, [1] * 8)
        other = self.walk(g, {*range(12, 19), 20}, strong, "prefix")
        self.assertEqual(events(other, "choose")[:-1], events(world, "choose")[:-1])
        self.assertEqual(
            events(other, "choose")[-1], (8, 7, 7, 244 / cap, 244 / cap, 244)
        )

    def test_cube_root_and_tolerance_on_both_sides_of_a_perfect_cube(self):
        for n in (4, 8, 16):
            c, _, mu = params(n)
            p = 1 << (n + 1).bit_length()
            cap = 100 * F(p + 1, p) ** (p // 2)
            cutoff = 100 + cap * mu * c / n
            for extra, expected in ((0, n - 1), (F(1, 1 << 200), n)):
                with self.subTest(n=n, extra=extra):
                    g = star([100] * (n - 1) + [cutoff + extra, 100])
                    words = star_script(n + 1, p // 2, [1] * (n - 1))
                    world = self.walk(g, set(range(n + 2, 2 * n + 1)), words, "prefix")
                    self.assertEqual(events(world, "block")[-1], (n, 100 / cap))
                    self.assertEqual(events(world, "choose")[-1][2], expected)

    def test_pilot_survives_a_block_change_with_its_records_and_original_c(self):
        # With W=1, Z=2, one preceding record is enough to veto using C_1.
        # Either a new pilot or the lower W changes the physical decision.
        g = star([100, 150, 100])
        for ticket, weight, replace, arm in (
            (1023, 1, False, 2),
            (0, F(1, 2), False, 1),
            (1023, 1, True, 1),
        ):
            words = [(2, 3)] + [(1, 0)] * 4
            words += [(pilot_bits(1), 0), (11, ticket), (18, 1 << 17), (16, 127)]
            pilots = [(1, 2, weight)]
            if replace:
                words += [(pilot_bits(2), 0), (21, (1 << 21) - 1), (18, 1 << 17)]
                pilots.append((2, 2, 1))
            else:
                words.append((pilot_bits(2), 1))
            world = self.walk(g, {4}, words, "prefix")
            self.assertEqual(events(world, "pilot"), pilots)
            self.assertEqual([row[2] for row in events(world, "choose")], [0, arm])


def direct(n, prices, active, records, h):
    """Apply every earlier marker separately to every eligible candidate."""
    c, b, mu = params(n)

    def x(u):
        return 1 + sum(max(0, u - m) ** 2 for m, _ in records.values()) / c

    def allowed(i):
        for g, (_, label) in records.items():
            if g >= i:
                continue
            prior = [prices[j] for j in active if j < g]
            if not prior:
                continue
            r = min(prior)
            if label * x(r) > b:
                continue
            gap = max(0, r - prices[i])
            if label**2 * x(r) * gap**2 <= b**2 * c / n:
                return False
        return True

    q = min(prices[i] for i in active if allowed(i))
    limit = q + mu * (c * x(q) / n + (q - h) ** 2)
    return next(i for i in active if prices[i] <= limit), q


def prepared(n, prices, records, h=F(1)):
    """Seed a synthetic block in exact integer units, bypassing long histories."""
    minima = [m for m, _ in records.values()]
    cap = 2 * lcm(*(v.denominator for v in [*prices, *minima]))
    g = star([int(v * cap) for v in prices])
    roads = RoadOrder(g, 0, 1, ())
    tape = Tape([(1, 0)] * (1 + len(prices)) + [(pilot_bits(n), 1)])
    stage = cells._Prefix(roads, F(cap), tape, None)
    stage.N = n
    stage.h = h
    stage.start_block()
    stage.marks = {g: u for g, (_, u) in records.items()}
    stage.values = [int(m * cap) for m in minima]
    return stage


def spacing(n):
    # At n=2^33, both Q/n and lambda=(17/16)^2 are rational squares.
    c, b, _ = params(n)
    a2 = c / n
    a = F(isqrt(a2.numerator), isqrt(a2.denominator))
    if a**2 != a2:
        raise AssertionError("fixture needs a rational square root")
    return b * a


class PrefixScan(TestCase):
    def test_first_threshold_equality_uses_the_second_comparison(self):
        n = 8
        c, b, _ = params(n)
        prices = [F(3, 4), F(1, 2), F(1, 2)]
        x = 1 + (prices[0] - prices[1]) ** 2 / c
        for delta, selected in ((0, 0), (F(1, 1 << 200), 2)):
            records = {1: (prices[1], b / x + delta)}
            stage = prepared(n, prices, records)
            self.assertEqual(stage.pick([0, 2]), (selected, prices[selected]))

    def test_second_threshold_equality_blocks_and_strict_excess_passes(self):
        n = 1 << 33
        prices = [F(7, 8), F(7, 8), F(1, 4)]
        exact = spacing(n) / (prices[0] - prices[2])
        for delta, selected in ((0, 0), (F(1, 1 << 200), 2)):
            records = {1: (prices[1], exact + delta)}
            stage = prepared(n, prices, records)
            self.assertEqual(stage.pick([0, 2]), (selected, prices[selected]))

    def test_recalculate_the_prefix_minimum_when_the_cheapest_arm_disappears(self):
        n = 1 << 33
        prices = [F(7, 8), F(1, 2), F(7, 8), F(3, 16)]
        records = {2: (prices[2], 2 * spacing(n))}
        stage = prepared(n, prices, records)
        self.assertEqual(stage.pick([0, 1, 3]), (1, prices[1]))
        self.assertEqual(stage.pick([0, 3]), (3, prices[3]))

    def test_an_arm_blocked_by_the_first_marker_still_sets_the_second_minimum(self):
        n = 1 << 33
        # Each marker demands a discount strictly above 1/2. The 5/8 arm
        # fails, but it lowers the next prefix price from 7/8 to 5/8.
        prices = [F(7, 8), F(1), F(5, 8), F(1), F(1, 4)]
        records = {g: (prices[g], 2 * spacing(n)) for g in (1, 3)}
        stage = prepared(n, prices, records)
        self.assertEqual(stage.pick([0, 2, 4]), (0, prices[0]))

    def test_expensive_final_price_cannot_pass_via_the_square_of_a_negative_gap(self):
        # The last price is 1/2 above r. Treating that as a discount would
        # keep every rank, including the incorrectly admitted 3/8 price.
        n = 1 << 33
        prices = [F(1, 2), F(1), F(3, 8), F(1)]
        records = {1: (prices[1], 4 * spacing(n))}
        stage = prepared(n, prices, records)
        self.assertEqual(stage.pick([0, 2, 3]), (0, prices[0]))

    def test_ignored_leading_marker_and_left_ties(self):
        prices = [F(7, 8), F(3, 4), F(1, 2), F(1, 2)]
        records = {0: (prices[0], F(1, 1 << 24))}
        stage = prepared(8, prices, records)
        self.assertEqual(stage.pick([1, 2, 3]), (2, prices[2]))

    def test_fresh_reference_scan_matches_all_earlier_markers(self):
        rng = Random(8913)
        for case in range(256):
            n = 1 << rng.randrange(2, 14)
            count = rng.randrange(5, 17)
            prices = [F(rng.randint(1, 16), 16) for _ in range(count)]
            h = F(rng.randint(1, 32), 32)
            marked = rng.sample(range(count), rng.randint(1, min(n - 1, count - 3)))
            records = {
                g: (
                    min(prices[g], F(rng.randint(1, 16), 16)),
                    F(rng.randint(1, 256), 256),
                )
                for g in marked
            }
            stage = prepared(n, prices, records, h)
            active = [i for i in range(count) if i not in records]
            for step in range(3):
                with self.subTest(case=case, step=step):
                    self.assertEqual(
                        stage.pick(active), direct(n, prices, active, records, h)
                    )
                active.remove(rng.choice(active))
