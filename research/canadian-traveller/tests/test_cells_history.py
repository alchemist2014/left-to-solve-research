"""History policy regressions for the priorities, cuts and dyadic clock."""

from fractions import Fraction as F

from ctp.graph import Graph
from tests.test_cells import ScriptedWalk, events, star


class History(ScriptedWalk):
    def test_mark_before_disconnected_position_blocks_the_cheaper_suffix(self):
        g = star([149, 100, 100])
        words = [(2, 3)] + [(1, 0)] * 4 + [(2, 3)]
        world = self.walk(g, {5}, words, "history")
        cap = 100 * F(5, 4) ** 3
        self.assertEqual(events(world, "record"), [(1, 99 / cap, 1)])
        self.assertEqual(
            events(world, "choose"),
            [
                (1, 1, 1, 100 / cap, 100 / cap, 100),
                (2, 0, 0, 149 / cap, 149 / cap, 149),
            ],
        )
        self.assertEqual([a.edge for a in world.log], [1, 5, 1, 0, 4])

    def test_original_price_clips_a_later_failure_on_a_longer_route(self):
        g = Graph(
            4,
            [
                (0, 2, 1),
                (2, 1, 3),
                (2, 3, 4),
                (3, 1, 1),
                (0, 1, 6),
            ],
        )
        world = self.walk(g, {1, 3}, [(2, 2), (1, 1), (2, 0), (2, 3)], "history")
        cap = F(25, 4)
        self.assertEqual(events(world, "round"), [(cap, (0, 4))])
        self.assertEqual(events(world, "failure"), [(1, False, 1), (3, True, 5)])
        self.assertEqual(
            events(world, "record"), [(0, 1 / cap, F(1, 4)), (0, 4 / cap, 1)]
        )
        self.assertEqual(
            events(world, "choose"),
            [
                (1, 0, 0, 4 / cap, 4 / cap, 4),
                (2, 0, 0, 4 / cap, 4 / cap, 6),
                (2, 1, 4, 6 / cap, 6 / cap, 6),
            ],
        )

    def test_previous_half_block_mean_and_floor_square_root_at_trial_32(self):
        # For N=32, floor(sqrt(N))=5. The gap of 35 is greater than T/5
        # and less than T/4. The last two prices distinguish the two rules.
        prices = [100] * 31 + [135, 100]
        g = star(prices)
        words = [(6, 29)] + [(1, 0)] * 34 + [(6, 63)] * 31
        world = self.walk(g, set(range(34, 65)), words, "history")
        cap = 100 * F(65, 64) ** 29
        self.assertTrue(cap / 5 < 35 < cap / 4)
        self.assertEqual(
            events(world, "block"),
            [(1, 1)] + [(n, 99 / cap) for n in (2, 4, 8, 16, 32)],
        )
        self.assertEqual(
            [item[2] for item in events(world, "choose")], [*range(31), 32]
        )

    def test_block_mean_uses_exactly_the_prior_block_with_no_running_update(self):
        g = star([100, 102, 105, 103, 100])
        words = [(3, 2)] + [(1, 0)] * 6 + [(3, 0)] * 4
        world = self.walk(g, {6, 7, 8, 9}, words, "history")
        cap = 100 * F(9, 8) ** 2
        self.assertEqual(
            events(world, "block"), [(1, 1), (2, 99 / cap), (4, F(205, 2) / cap)]
        )
        self.assertEqual([row[0] for row in events(world, "choose")], [1, 2, 2, 4, 4])
