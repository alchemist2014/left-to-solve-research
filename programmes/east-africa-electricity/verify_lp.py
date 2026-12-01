"""Independently minimize the three planning objectives over each annual prefix."""
import csv
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

with Path(__file__).with_name("panel.csv").open() as source:
    entries = list(csv.DictReader(source))
codes = sorted({row["country_code"] for row in entries})
by_year = {}
for row in entries:
    year = int(row["year"])
    by_year.setdefault(year, {})[row["country_code"]] = (
        (100 - float(row["access_percent"])) * int(row["population"]) / 100
    )
years = sorted(by_year)
series = np.array([[by_year[t][i] for i in codes] for t in years])


def optimize(values, mode):
    periods, countries = values.shape
    # Decision variables are supplemental stocks at each date, plus one capacity.
    size = values.size + 1
    matrix, limits = [], []
    bounds = [(0, amount) for amount in values.flat] + [(0, None)]
    for t in range(periods):
        current = slice(t * countries, (t + 1) * countries)
        if mode == "bloc":
            row = np.zeros(size)
            row[current] = -1
            matrix.append(row)
            limits.append(sum(values[0]) - sum(values[t]))
        for i in range(countries):
            j = current.start + i
            if mode != "bloc":
                row = np.zeros(size)
                row[j] = -1
                matrix.append(row)
                limits.append(values[0, i] - values[t, i])
            if t and mode == "persistent":
                row = np.zeros(size)
                row[j - countries], row[j] = 1, -1
                matrix.append(row)
                limits.append(0)
        row = np.zeros(size)
        row[current], row[-1] = 1, -1
        matrix.append(row)
        limits.append(0)
    objective = np.zeros(size)
    objective[-1] = 1
    result = linprog(objective, A_ub=matrix, b_ub=limits, bounds=bounds, method="highs")
    assert result.success, result.message
    return result.fun


for end in range(1, len(series) + 1):
    values = series[:end]
    gap = values - values[0]
    positive = gap.clip(min=0)
    expected = [max(0, gap.sum(axis=1).max()), positive.sum(axis=1).max(), positive.max(axis=0).sum()]
    observed = [optimize(values, mode) for mode in ("bloc", "reassignable", "persistent")]
    np.testing.assert_allclose(observed, expected, atol=0.0001, rtol=0)
    print(years[end - 1], *(f"{value:.3f}" for value in observed))
