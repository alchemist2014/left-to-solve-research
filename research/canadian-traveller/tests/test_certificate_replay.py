from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from experiments.certificate_replay import validate_sources, check_inputs, batches
from experiments.raw import digest


class Integrity(unittest.TestCase):
    def test_changed_input(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/"file"
            p.write_bytes(b"immutable")
            expected = {p:digest(p)}
            check_inputs(expected)
            p.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError,"changed"):
                check_inputs(expected)

    def test_missing_pairing(self):
        sites = [11,22]
        cases = {"a":[4,5],"b":[]}
        source = dict(sites={11:0,22:1},cases={"a":[6,9],"b":[]})
        validate_sources(source,sites,cases)
        for bad in (dict(sites={11:0,23:1}),dict(cases={"a":[6],"b":[]}),
                    dict(cases={"a":[6,9],"x":[]})):
            with self.assertRaises(ValueError):
                validate_sources({**source,**bad},sites,cases)

    def test_raw_pairing_uses_original_local_control(self):
        data = [{"case":"a","opt":12,"s":s,"t":1-s,
                 "shortest-local":{"cost":13}} for s in (0,1)]
        rows = batches(data,[0,1],{"a":[]},True)
        self.assertEqual(rows[0][1][0]["baseline"],13)
        data[1]["s"] = 0
        with self.assertRaises(ValueError):
            batches(data,[0,1],{"a":[]},True)
