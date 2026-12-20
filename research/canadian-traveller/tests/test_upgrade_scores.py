"""Adversarial checks of score aggregation and physical nonuniqueness."""
import copy
from itertools import accumulate
import json
import random
import unittest

from experiments.staged.upgrades import (aggregate, annotated, count, after, physical,
                                         pick, pair_gain, validate)
from experiments.staged_audit.upgrades import compare


class Scoring(unittest.TestCase):
    def setUp(self):
        self.p = [[0,2,5,9,18], [0,1,2,12]]
        self.a = [0,0,2,9,1,1]
        self.b = [1,0,2,6,0,0]
        self.rows = [[1,2,27,[self.a,self.b],[[0,0,2,1,0,2,13]]],
                     [2,1,20,[[1,0,2,6,0,0]],[]]]

    def test_frozen_ledgers(self):
        from pathlib import Path
        import tempfile
        from unittest.mock import patch
        from experiments.staged_audit.upgrades import Archive
        with tempfile.TemporaryDirectory() as t:
            frozen = Path(t) / 'archive'
            frozen.mkdir()
            target = frozen / 'record.json.gz'
            target.write_bytes(b'preserved')
            work = Path(t) / 'work'
            work.mkdir()
            (work / target.name).symlink_to(target)
            obj = Archive.__new__(Archive)
            obj.folder, obj.full, obj.files = work, True, {}
            with patch('experiments.staged_audit.replay.HERE', frozen):
                with self.assertRaises(ValueError):
                    obj.entry('record', lambda: [])
            self.assertEqual(target.read_bytes(), b'preserved')

    def test_exact_count(self):
        rng = random.Random(70)
        for n in range(1,16):
            prefix = list(accumulate([rng.randint(1,10) for _ in range(n)],initial=0))
            for cap in [-1,0,3,6,11,17]:
                self.assertEqual(count(prefix,cap), sum(
                    j-i==1 or cap<0 or prefix[j]-prefix[i] <= cap
                    for i in range(n) for j in range(i+1,n+1)))

    def test_scores_and_physical_intervals(self):
        stats = physical(self.rows, self.p, 5)
        self.assertEqual(stats['winner'], (1,0,2))
        self.assertEqual(stats['physical_ties'], [(1,0,1),(1,0,2)])
        self.assertEqual(stats['saved'], 12)
        self.assertEqual(stats['second_distinct'], 9)
        self.assertEqual(stats['strictly_beaten'], 1)
        self.assertEqual(stats['events'], 3)
        self.assertEqual(stats['positive_physical'], 4)
        self.assertEqual(stats['physical_events'], 6)
        self.assertEqual(after(self.rows, (1,0,1)), [21,14])
        self.assertEqual(after(self.rows, (0,1,1)), [18,20])
        self.assertEqual(after(self.rows, (0,2,1)), [27,20])
        a,b = pick(self.rows)
        self.assertEqual(a['overall'], 19)
        self.assertEqual(a['optimal_pair_count'], 1)
        self.assertEqual(a['leading'][0]['overlap'], 6)
        self.assertEqual(a['leading'][0]['joint'], 4)
        self.assertEqual(b, [14,14])
        validate(self.rows, [(1,2),(2,1)], [27,20], [14,12], self.p, 5)

    def test_cap_agreement_and_dominated_winners(self):
        from experiments.staged_audit.upgrades import check_allowances, pair_ties
        curves = [[(0,27),(1,18),(2,14)], [(0,20),(1,14)]]
        check_allowances(self.rows,curves)
        curves[-1].append((2,13))
        with self.assertRaises(ValueError):
            check_allowances(self.rows,curves)
        def fixture(plan,prices):
            if plan[0][0] == 1:
                self.assertEqual(prices,[21,14])
                return [[1,2,21,[[0,0,2,7,1,1]],[]],[2,1,14,[],[]]]
            self.assertEqual(prices,[18,20])
            return [[1,2,18,[[1,0,2,4,0,0]],[]], [2,1,20,[[1,0,2,6,0,0]],[]]]
        score,target = pick(self.rows)
        tied = pair_ties(fixture,self.rows,target,score,self.p,5)
        self.assertEqual(tied,[(a,b) for a in [(0,0,2),(0,1,1)] for b in [(1,0,1),(1,0,2)]])
        score['optimal_pair_count'] = 2
        with self.assertRaises(ValueError):
            pair_ties(fixture,self.rows,target,score,self.p,5)

    def test_pair_with_unlisted_first_half(self):
        # The left endpoint is not a single representative. Its one position
        # is enough to help in one direction, given the other fixed reports.
        one,two = [0,0,2,1,0,0],[0,1,2,1,2,2]
        x = [0,0,1,0,1,2,1]
        data = [[1,2,7,[one],[x]],[2,1,7,[two],[x]]]
        score, values = pick(data)
        self.assertEqual(values,[6,6])
        self.assertEqual(score['best_same']['singles'],[1,1])
        self.assertEqual(score['leading'][0]['singles'],[1,1])

    def test_counterexamples(self):
        pairs = [((0,0,1), (1,0,1)), ((0,0,1), (0,1,1))]
        a,b = pairs[0]
        for choice in pairs:
            self.assertEqual(aggregate([({}, {choice:9})])['overall'], 9)
        self.assertIsNone(aggregate([({a:9}, {})])['optimal_pair_count'])
        records = [({a:6,b:1}, {pairs[1]:10}), ({b:7}, {})]
        self.assertEqual(aggregate(records)['overall'], 13)
        self.assertEqual(pair_gain(*records[0], *pairs[1]),10)
        with self.assertRaises(ValueError):
            aggregate([({a:9}, {(a,b):9})])

    def test_mutate_normalization(self):
        def encoded(rows):
            return [json.dumps(row).encode('ascii') for row in rows]
        rows = self.rows
        reverse = [[s,t,d,[z[:4] for z in one],extra] for s,t,d,one,extra in rows]
        keys = [(1,2),(2,1)]
        self.assertEqual(compare(encoded(rows),encoded(reverse),keys,True),rows)
        for bad in (reverse[:-1], reverse*2, reverse[::-1], rows):
            with self.assertRaises(ValueError):
                compare(encoded(rows),encoded(bad),keys,True)
        for h, value in ((0,True),(1,3),(2,27.0),(3,[]),(4,[])):
            bad = copy.deepcopy(reverse)
            bad[0][h] = value
            with self.assertRaises(ValueError):
                compare(encoded(rows),encoded(bad),keys,True)
        for version in ([self.b,self.a],[self.a,self.a],[[1,0,2,5,1,2]],
                        [[0,0,1,1,1,0]],[self.a[:-1]],[[0,0,1,0,0,0]]):
            bad = copy.deepcopy(rows[0])
            bad[3] = version
            with self.assertRaises(ValueError):
                annotated(bad)
        for direct, expected, length in (([15,15],[27,20],1), ([10,9],[27,20],5),
                                         ([18,11],[27,20],5), ([14,12],[28,20],5)):
            with self.assertRaises(ValueError):
                validate(rows,keys,expected,direct,self.p,length)
