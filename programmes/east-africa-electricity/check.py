"""Reproduce the endpoint and annual benchmarks with exact rational arithmetic."""
import csv
from fractions import Fraction as F
from pathlib import Path

YEARS = list(range(2015, 2025))
CODES = "BDI COD KEN RWA SOM SSD TZA UGA".split()


def read_panel():
    with Path(__file__).with_name("panel.csv").open() as source:
        rows = list(csv.DictReader(source))
    panel = {(r["country_code"], int(r["year"])): (int(r["population"]), F(r["access_percent"])) for r in rows}
    assert len(panel) == len(rows) == 80
    assert set(panel) == {(i, t) for i in CODES for t in YEARS}
    assert all(p > 0 and 0 <= a <= 100 for p, a in panel.values())
    return panel


def main():
    panel = read_panel()
    unserved = {key: p * (1 - a / 100) for key, (p, a) in panel.items()}
    running = dict.fromkeys(CODES, 0)
    capacity = 0
    bloc_peak = 0
    for t in YEARS:
        change = {i: unserved[i, t] - unserved[i, YEARS[0]] for i in CODES}
        need = {i: max(0, v) for i, v in change.items()}
        for i in CODES:
            running[i] = max(running[i], need[i])
            assert running[i] <= unserved[i, t]
        capacity = max(capacity, sum(need.values()))
        bloc_peak = max(bloc_peak, sum(change.values()))
        print(t, "bloc delta", float(sum(change.values())), "annual country gaps", float(sum(need.values())), "persistent stock", float(sum(running.values())))
    for i in CODES:
        p0, a0 = panel[i, YEARS[0]]
        p1, a1 = panel[i, YEARS[-1]]
        delta = change[i]
        assert a1 > a0
        assert abs(delta) > F(1, 2000) * (p0 + p1)  # ±0.05 percentage point at both endpoints
        print(i, "change", float(delta), "break-even percent", float(100 * (1 - unserved[i, YEARS[0]] / p1)), "peak", float(running[i]))
    for t in (YEARS[0], YEARS[-1]):
        pop = sum(panel[i, t][0] for i in CODES)
        total = sum(unserved[i, t] for i in CODES)
        print(t, "total without access", float(total), "weighted access percent", float(100 * (1 - total / pop)))
    print("peak pooled requirement", float(bloc_peak), "peak reassignable requirement", float(capacity))
    print("sum of country peaks", float(sum(running.values())))


if __name__ == "__main__":
    main()
