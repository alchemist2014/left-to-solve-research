"""Semantic tests for the supplementary raw-segment replay."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from .direct import verify
from .driver_test import fixture


def exercise(binary, work):
    _,rows = fixture(work)
    def check(data):
        return verify(binary, work, work/"raw.txt", data)
    totals = check(rows)["totals"]
    expected = dict(pairs=60, rows=240, plans=246, checks=14, paths=63,
                    traversals=9+5+58*3, distinct_ids=9+5+58*3,
                    exact_caps=2, overlong=3)
    for k,v in expected.items():
        if totals[k] != v:
            raise AssertionError((k,totals[k],v))
    for change in (
        lambda a:a[0]["plans"][0].update(path=[1]),
        lambda a:a[0]["plans"][1].update(length=47501),
        lambda a:a[4]["plans"][1].update(digest=sha256(b"10 11,12").hexdigest()),
        lambda a:a[3]["plans"][0].update(digest=sha256(b"5,6,7,8").hexdigest()),
        lambda a:a[8].update(mandatory=2),
        lambda a:a[7].update(opt=17001),
    ):
        trial = deepcopy(rows)
        change(trial)
        try:
            check(trial)
        except (ValueError, RuntimeError):
            continue
        raise AssertionError("corrupt witness accepted")
    print("PASS 246 direct raw witnesses and 6 corruptions")


if __name__ == "__main__":
    binary = Path(sys.argv[1]).resolve()
    with TemporaryDirectory(dir=binary.parent) as folder:
        exercise(binary,Path(folder))
