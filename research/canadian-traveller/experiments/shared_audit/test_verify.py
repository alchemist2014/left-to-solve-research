"""Panel completeness, strict JSON, exact site order, and metric checks."""
import copy
import json
import unittest
from unittest.mock import patch
from pathlib import Path
from tempfile import TemporaryDirectory

from . import verify
from .verify import encode_clause, encode_plan, parse, validate_index


SITES = [37, 82]
PLAN = {'reports': [[1, 1, 2]], 'trips': [[37, 82, 10, 15, [1]], [82, 37, 10, 10, [0]]]}


class Verification(unittest.TestCase):
    def test_plan_and_summary(self):
        payload, stats = encode_plan(PLAN, SITES, '250m')
        self.assertEqual(payload, 'P 25000 1 1 1 2\nF 37 82 10 15 1 1\nF 82 37 10 10 1 0\n')
        self.assertEqual(stats['mean_ratio'], 1.25)
        self.assertEqual(stats['mean_extra_km'], 0.000025)
        self.assertEqual(stats['p95_ratio'], 1.5)
        self.assertEqual(stats['shortest'], 1)
        zero = {'reports': [], 'trips': [[37, 82, 10, -1, []], PLAN['trips'][1]]}
        _, stats = encode_plan(zero, SITES, 'none')
        self.assertEqual(stats['guaranteed'], 1)
        self.assertEqual(stats['connected'], 2)
        self.assertEqual(stats['mean_ratio'], 1)

    def test_bad_panels(self):
        for key, replacement in (
            ('reports', [[True, 1, 2]]), ('reports', [[0, -1, 2]]), ('reports', [[0, 0, 0]]),
            ('reports', PLAN['reports'] * 2), ('trips', PLAN['trips'][1:]),
            ('trips', PLAN['trips'][1:] * 2), ('trips', [[37, 37, 3, 3, [0]], PLAN['trips'][1]]),
            ('trips', [[37, 82, 10, -1, []], PLAN['trips'][1]]),
            ('trips', [[37, 82, 10, 21, [1]], PLAN['trips'][1]]),
            ('trips', [[37, 82, 10, 15, [True]], PLAN['trips'][1]])):
            broken = copy.deepcopy(PLAN)
            broken[key] = replacement
            with self.subTest(key=key, value=replacement), self.assertRaises(ValueError):
                encode_plan(broken, SITES, 'full')
        for rule in ('none', 'other'):
            with self.assertRaises(ValueError):
                encode_plan(PLAN, SITES, rule)

    def test_clause(self):
        good = [37, 82, [[0, 2], [2, 2]]]
        self.assertEqual(encode_clause(good, SITES), 'C 37 82 2 0 2 2 2\n')
        for bad in ([37, 82, []], [37, 82, [[0, 2], [0, 1]]], [37, 82, [[2, 0]]],
                    [37, 83, [[0, 1]]], [37, 37, [[0, 1]]], [37, 82, [[0, True]]]):
            with self.assertRaises(ValueError):
                encode_clause(bad, SITES)

    def test_index_metadata(self):
        base = Path(__file__).resolve().parents[1] / 'results/shared'
        cached = parse((base / 'summary.json').read_bytes())['index']
        fixed = copy.deepcopy(cached['inputs'])
        with TemporaryDirectory() as directory:
            root = Path(directory)
            site_text = json.dumps({'sites': {str(k): 0 for k in cached['sites']}})
            (root / 'raw.json').write_text(site_text)
            def run(info, *, digest=verify.INDEX_SHA):
                # Whitespace and key order do not affect the metadata check.
                data = dict(reversed(list(info.items())))
                (root / 'index.json').write_text(json.dumps(data, indent=3))
                with patch.object(verify, 'snapshot', return_value=digest), \
                     patch.object(verify, 'DATA', root):
                    return validate_index(root, fixed)

            self.assertEqual(run(cached), cached)
            with self.assertRaises(ValueError):
                run(cached, digest='0'*64)
            cached['inputs']['sources']['extra'] = 'abc'
            with self.assertRaises(ValueError):
                run(cached)
            fixed['sources']['extra'] = 'abc'
            self.assertEqual(run(cached), cached)

            nested = cached['chains'].copy()
            nested['retained_segments'] += 1
            for key, value in (('mandatory_steps', 123456789), ('directions', 0),
                               ('changed_edges', float(cached['changed_edges'])),
                               ('chains', nested), ('injected', True)):
                with self.subTest(field=key), self.assertRaises(ValueError):
                    run({**cached, key: value})
            del cached['mandatory_steps']
            with self.assertRaises(ValueError):
                run(cached)

    def test_bad_json_or_hash(self):
        for raw in ('{"x":1,"x":2}', '[NaN]', '[Infinity]'):
            with self.assertRaises(ValueError):
                parse(raw)
        with TemporaryDirectory() as directory:
            parent = Path(directory)
            metadata = {'sites': SITES[::-1], 'inputs': {}, 'index': '0'*64}
            (parent/'index.json').write_text(json.dumps(metadata))
            (parent/'index.txt').write_text('wrong')
            with self.assertRaises(ValueError):
                validate_index(parent, {})


if __name__ == '__main__':
    unittest.main()
