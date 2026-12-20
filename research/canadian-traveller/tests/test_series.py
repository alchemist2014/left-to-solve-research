"""Executable boundary cases for randomized two-terminal series-parallel travel."""

from fractions import Fraction as F
import unittest

from ctp import series
from ctp.graph import Graph
from ctp.sim import World, audit, replay, simulate
from ctp.guard import restart


class Tape:
    def __init__(self, *, top=True, words=()):
        self.widths = []
        self.words = list(words)
        self.top = top

    def getrandbits(self, width):
        self.widths.append(width)
        if self.words:
            expected, value = self.words.pop(0)
            if expected != width or not 0 <= value < 1 << width:
                raise RuntimeError(('wrong draw', expected, width, value))
            return value
        return (1 << width) - 1 if self.top else 0


class Expression(unittest.TestCase):
    def test_endpoints_and_order(self):
        g = Graph(4, [(1, 0, 3), (0, 1, 7), (3, 1, 5), (3, 2, 2), (2, 0, 4)])
        self.assertEqual(len(series.decompose(g, 0, 3)), 9)
        for s, t in ((0, 3), (3, 0)):
            e = series.decompose(g, s, t)
            self.assertEqual(e[-1][1:3], (s, t))
            for blocked in ([], [0], [2], [1, 4]):
                w = simulate(g, s, t, blocked, 9, strategy=series.navigate, expression=e)
                self.assertEqual(w.length, audit(g, s, t, blocked, w.log))
                replay(g, s, t, w.log, 9, strategy=series.navigate, expression=e)
                self.assertEqual(w.log, simulate(g, s, t, blocked, 9, strategy=restart).log)
        with self.assertRaises(ValueError):
            simulate(g, 0, 3, [], 9, strategy=series.navigate, expression=e)

    def test_unusable(self):
        def stop(*args):
            self.fail('motion before verification')

        for roads in [
            [(0, 1), (1, 3), (0, 2), (2, 3), (1, 2)],
            [(0, 1), (2, 3)],
            [(0, 3), (0, 1), (0, 2)],
            [(0, 3), (1, 2)],
            [(0, 3), (1, 1)],
            [],
        ]:
            g = Graph(4, [(u, v, 1) for u, v in roads])
            with self.assertRaises(ValueError):
                series.navigate(g, 0, 3, stop, k=0)
        g = Graph(3, [(0, 1, 1), (1, 2, 1)])
        for k in (True, -1, 0.5):
            with self.assertRaises(ValueError):
                series.navigate(g, 0, 2, stop, k=k)
        with self.assertRaises(ValueError):
            series.navigate(g, 0, 0, stop)

    def test_malformed_expression(self):
        g = Graph(3, [(0, 1, 1), (1, 2, 1)])
        a, b = ('E', 0, 1, (0,)), ('E', 1, 2, (1,))
        top = ('S', 0, 2, (0, 1))
        for expression in (
            [],
            [top],
            [a],
            [b, a, top],
            [a, b, ('P', 0, 2, (0, 1))],
            [a, b, ('S', 0, 2, (0, 0))],
            [a, b, ('S', 0, 2, (0, 2))],
            [a, b, ('S', 0, 2, (-1, 1))],
            [a, b, ('S', 0, 2, (0, True))],
            [a, b, ('S', 0, 2, (0,))],
            [a, b, ('Z', 0, 2, (0, 1))],
            [('E', 0, 1, (False,)), b, top],
            [('E', 0, 1, (0, 1)), b, top],
            [('E', 0, 1, (1,)), b, top],
            [a, b, top, top],
            [a, b, (7,)],
        ):
            with self.assertRaises(ValueError):
                series.navigate(g, 0, 2, self.fail, expression=expression)
        g = Graph(3, [(0, 1, 1), (1, 2, 1)] * 2)
        expr = [
            a,
            b,
            top,
            ('E', 0, 1, (2,)),
            ('E', 1, 2, (3,)),
            ('S', 0, 2, (3, 4)),
            ('P', 0, 2, (2, 5)),
        ]
        with self.assertRaises(ValueError):
            series.navigate(g, 0, 2, self.fail, expression=expr)
        self.assertEqual(series.decompose(g, 0, 2)[-1][0], 'S')

    def test_exhaustion(self):
        g = Graph(3, [(0, 1, 1), (1, 2, 1)])
        with self.assertRaisesRegex(ValueError, 'blockage count'):
            series.navigate(g, 0, 2, World(g, 0, 2, [1]).attempt, k=0)
        with self.assertRaisesRegex(ValueError, 'surviving'):
            series.navigate(g, 0, 2, World(g, 0, 2, [1]).attempt, k=1)


class Boundaries(unittest.TestCase):
    def test_bound_and_no_path(self):
        for invalid in (None, -1, 0.0, True):
            with self.assertRaises(ValueError):
                series.parameters(invalid)
        g = Graph(3, [(0, 1, 1), (1, 2, 1)])
        w = World(g, 0, 2, [1])
        expr = series.decompose(g, 0, 2)
        with self.assertRaisesRegex(ValueError, 'surviving'):
            series._execute(g, 0, 2, w.attempt, expr, series.parameters(2703), k=1)
        for wrong in (False, [('E', 0, 2, (0,))]):
            with self.assertRaises(ValueError):
                series.validate(g, 0, 2, wrong)

    def test_parameters(self):
        self.assertIsNone(series.parameters(2702))
        settings = series.parameters(2703)
        self.assertEqual(
            (settings.n, settings.quota, settings.rate, settings.bits, settings.mark),
            (2, 1352, 208, 46, 10),
        )
        for k in (2704, 4095, 4096, 12000, 101009, 10**18):
            c = series.parameters(k)
            size, ell = k + 1, (2 * k + 1).bit_length()
            self.assertLessEqual(c.n**4 * ell**2, size)
            self.assertLess(size, (c.n + 1) ** 4 * ell**2)
            self.assertTrue(F(c.n**2, 2 * size) < F(1, 1 << c.mark) <= F(c.n**2, size))
            self.assertEqual(c.bits, (size**4 - 1).bit_length())

    def test_gap_draws(self):
        p = series.parameters(2703)
        self.assertEqual(p.signal(100, None), 1 << 46)
        self.assertEqual(p.signal(100, 0), 0)
        self.assertEqual(p.signal(208, 1), 1 << 46)
        self.assertEqual(p.signal(209, 10), 1 << 46)
        self.assertEqual(p.signal(624, 1), ((1 << 46) + 2) // 3)
        self.assertEqual(p.signal(F(32, 3), F(1, 32)), 39 << 40)

    def test_prefix_does_not_see_the_hidden_world(self):
        g = Graph(3, [(0, 1, 1)] * 2702 + [(1, 2, 2)])
        results = []
        for closed in ({0, 1, 4}, {0, 1, 2, 3, 4}):
            w, bits = World(g, 0, 2, closed), Tape()
            prefix = []

            def attempt(edge):
                prefix.append((edge, len(bits.widths)))
                return w.attempt(edge)

            series.navigate(g, 0, 2, attempt, k=2703, bitsource=bits)
            results.append((prefix, w.log))
        p, q = results
        self.assertEqual(p[0][:3], q[0][:3])
        self.assertEqual(p[1][:2], q[1][:2])
        self.assertNotEqual(p[1][2], q[1][2])

    def test_long_series(self):
        n = 3001
        g = Graph(n + 1, [(i, i + 1, 1) if i % 2 else (i + 1, i, 1) for i in range(n)])
        edges = [('E', i, i + 1, (i,)) for i in range(n)]
        left, right = list(edges), list(edges)
        la, ra = 0, n - 1
        for i in range(1, n):
            left.append(('S', 0, i + 1, (la, i)))
            right.append(('S', n - 1 - i, n, (n - 1 - i, ra)))
            la, ra = len(left) - 1, len(right) - 1
        for expr in (None, left, right):
            w = simulate(g, 0, n, [], 4, strategy=series.navigate, k=2703, expression=expr)
            self.assertEqual((w.length, len(w.log), w.position), (n, n, n))
            self.assertEqual([a.edge for a in w.log], list(range(n)))

    def test_real_prefix_activation(self):
        g = Graph(3, [(0, 1, 1)] * 2702 + [(1, 2, 2)])
        for k in (2703, None, 10**70):
            w = World(g, 0, 2, range(1352))
            bits = Tape()
            series.navigate(g, 0, 2, w.attempt, k=k, bitsource=bits, notes=w.notes)
            self.assertEqual((w.position, w.length, len(w.log)), (2, 3, 1354))
            self.assertEqual([a.edge for a in w.log[:-2]], list(range(1352)))
            self.assertEqual(bits.widths[:2705], [46] + [10, 46] * 1352)
            self.assertEqual(sum(x[0] == 'activate' for x in w.notes), 1)
            self.assertEqual(sum(x[0] == 'inner' for x in w.notes), 1)
        w = World(g, 0, 2, [0, 1])
        bits = Tape()
        series.navigate(g, 0, 2, w.attempt, k=2702, bitsource=bits)
        self.assertFalse(bits.widths)

    def test_overflow_and_exit(self):
        for h, total in ((128, 384), (129, 895)):
            g = Graph(
                3,
                [(0, 1, 255)]
                + [(1, 2, j) for j in range(1, h + 2)]
                + [(1, 2, 10000)] * (2701 - h),
            )
            w = World(g, 0, 2, range(1, h + 1))
            bits = Tape()
            series.navigate(g, 0, 2, w.attempt, k=2703, bitsource=bits, notes=w.notes)
            self.assertEqual(w.length, total)
            self.assertEqual(sum(x[0] == 'overflow' for x in w.notes), h - 128)
            self.assertEqual(sum(x[0] == 'round' for x in w.notes), h - 127)
            self.assertEqual(w.length, audit(g, 0, 2, w.blocked, w.log))

    def test_fractional_signal_and_invariance(self):
        m = 1 << 46
        for scale in (F(1), F(1, 3), F(1 << 160, 5)):
            g = Graph(
                3,
                [
                    (0, 1, scale * 8),
                    (0, 1, scale * 2),
                    (1, 2, scale * 2),
                    (1, 2, scale * 2),
                    (1, 2, scale * F(65, 32)),
                ]
                + [(1, 2, scale * 30)] * 2698,
            )
            expr = [('E', u, v, (i,)) for i, (u, v, _) in enumerate(g.edges)]
            expr.extend(
                [
                    ('P', 0, 1, (0, 1)),
                    ('P', 1, 2, tuple(range(2, 2703))),
                    ('S', 0, 2, (2703, 2704)),
                ]
            )
            for hit in (0, 1):
                bits = Tape(
                    words=[
                        (46, 3 * m // 8 - 1),
                        (1, 0),
                        (10, 0),
                        (46, m - 1),
                        (10, 1),
                        (46, 39 * m // 64 - hit),
                    ]
                )
                w = World(g, 0, 2, {2, 3})
                series.navigate(g, 0, 2, w.attempt, expression=expr, bitsource=bits, notes=w.notes)
                self.assertEqual(F(w.length, g.scale), scale * F(449 + 512 * hit, 32))
                self.assertEqual(w.length, audit(g, 0, 2, w.blocked, w.log))
                self.assertFalse(bits.words)
                self.assertEqual(bits.widths, [46, 1, 10, 46, 10, 46])


if __name__ == '__main__':
    unittest.main()
