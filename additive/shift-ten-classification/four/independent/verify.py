"""Cross-check the shift-ten marked four-position enumeration."""
import hashlib
import itertools
import json
import math
import subprocess
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

INPUT = Path(__file__).resolve().parent / "inputs"
POSITIONS = (1, 2, 4, 8)


def fold(x, modulus):
    return min(x % modulus, (-x) % modulus)


def sums(coins, modulus):
    return {
        sum(subset) % modulus
        for size in range(len(coins) + 1)
        for subset in itertools.combinations(coins, size)
    }


def marked_dilations(orbits, modulus):
    half = modulus // 2
    keys = set()
    dilations = set()
    for representative in orbits:
        assert sum(x % 2 for x in representative) >= 2 and half not in representative
        for unit in range(1, modulus):
            if math.gcd(unit, modulus) == 1:
                dilations.add(tuple(sorted(fold(unit * x, modulus) for x in representative)))
    for coins in sorted(dilations):
        choices = [[x for x in coins if fold(x, half) == p] for p in POSITIONS]
        for marked in itertools.product(*choices):
            assert len(set(marked)) == 4
            mask = sum((x % 2) << j for j, x in enumerate(marked))
            exterior = tuple(x for x in coins if x not in marked)
            assert (mask, exterior) not in keys
            keys.add((mask, exterior))
    return keys, len(dilations)


def direct_rank_six():
    modulus, half = 74, 37
    keys = set()
    for mask in range(16):
        core = [p if p % 2 == (mask >> j & 1) else p + half for j, p in enumerate(POSITIONS)]
        for exterior in itertools.combinations(range(1, half), 2):
            if len(sums(core + list(exterior), modulus)) == 64:
                keys.add((mask, exterior))
    return keys


def witness(coins):
    n = len(coins)
    modulus = (1 << n) + 10
    half = modulus // 2
    assert len(sums(coins, modulus)) == 1 << n
    assert half not in coins and sum(x % 2 for x in coins) >= 2

    def longest(mod, starts):
        available = {fold(x, mod) for x in coins}
        best = ()
        for start in starts:
            trace = []
            x = fold(start, mod)
            while x in available and x not in trace:
                trace.append(x)
                x = fold(2 * x, mod)
            if len(trace) > len(best):
                best = tuple(trace)
        return {"length": len(best), "example_folded": best}

    units = [u for u in range(1, half) if math.gcd(u, half) == 1]
    physical_units = [u for u in range(1, modulus) if math.gcd(u, modulus) == 1]
    return {
        "coins": coins, "modulus": modulus, "distinct_sums": 1 << n,
        "projected_unit_run": longest(half, units),
        "physical_even_run": longest(modulus, (2 * u for u in units)),
        "physical_unit_run": longest(modulus, physical_units),
    }


def key_stats(keys, n):
    modulus = (1 << n) + 10
    half = modulus // 2
    no_even = Counter()
    no_four = 0
    multi = set()
    for key in keys:
        mask, exterior = key
        core = [p if p % 2 == (mask >> i & 1) else half + p for i, p in enumerate(POSITIONS)]
        coins = core + list(exterior)
        present = {fold(x, modulus) for x in coins}
        def contains_run(start, length):
            return all(fold(start * 2**j, modulus) in present for j in range(length))
        if not any(contains_run(2*u, 3) for u in range(1, half) if math.gcd(u, half) == 1):
            no_even[mask] += 1
        if sum(x % 2 for x in coins) >= 2:
            multi.add(key)
            if not any(contains_run(u, 4) for u in range(1, modulus) if math.gcd(u, modulus) == 1):
                no_four += 1
    return multi, [no_even[i] for i in range(16)], no_four


def instrumented_search():
    # Add a record at the existing successful leaf. All search predicates remain as supplied.
    source = (INPUT / "blocks.cpp").read_text()
    old = "++per[mask];"
    assert source.count(old) == 1
    extra = """
        cerr << n << ' ' << mask << ' ' << odd;
        for(int i=4;i<n;++i) cerr << ' ' << coins[i];
        cerr << '\\n';
    """
    with tempfile.TemporaryDirectory() as tmp:
        cpp = Path(tmp) / "trace.cpp"
        exe = Path(tmp) / "trace"
        cpp.write_text(source.replace(old, old + extra))
        subprocess.run(["g++", "-std=c++17", "-O3", str(cpp), "-o", str(exe)], check=True)
        proc = subprocess.run([str(exe)], text=True, capture_output=True, check=True)
    assert json.loads(proc.stdout) == json.loads((INPUT / "blocks.json").read_text())
    all_keys = defaultdict(dict)
    for row in proc.stderr.splitlines():
        n, mask, odd, *exterior = map(int, row.split())
        key = mask, tuple(exterior)
        assert key not in all_keys[n]
        all_keys[n][key] = odd
    return all_keys


def summary(keys):
    by_mask = Counter(mask for mask, _ in keys)
    encoded = json.dumps(sorted(keys), separators=(",", ":")).encode()
    return {
        "normalized_marked_count": len(keys), "per_mask": [by_mask[i] for i in range(16)],
        "sorted_key_sha256": hashlib.sha256(encoded).hexdigest(),
    }


def main():
    published = json.loads((INPUT / "blocks.json").read_text())
    observed = instrumented_search()
    results = {"rank_comparisons": [], "sharp_witnesses": []}
    for n, filename in ((6, None), (7, "rank7.json"), (8, "rank8.json"), (9, "rank9-full.json")):
        modulus = (1 << n) + 10
        claimed = next(row for row in published if row["n"] == n)
        assert len(observed[n]) == claimed["normalized_systems"]
        multi = {key for key, parity in observed[n].items() if parity >= 2}
        assert len(multi) == claimed["at_least_two_odd"]
        if filename is None:
            direct = direct_rank_six()
            assert direct == set(observed[n])
            result = {"rank": n, "literal_powerset_trials": 16 * math.comb(36, 2),
                      "all_parities": summary(direct)}
        else:
            record = json.loads((INPUT / filename).read_text())
            assert record["n"] == n
            direct, dilations = marked_dilations(record["orbits"], modulus)
            assert direct == multi
            result = {"rank": n, "source_orbits": len(record["orbits"]),
                      "distinct_folded_dilations": dilations}
        direct_multi, no_even, no_four = key_stats(direct, n)
        assert direct_multi == multi
        assert no_even == claimed["no_even_triple_by_mask"]
        assert sum(no_even) == claimed["no_even_triple"]
        assert no_four == claimed["multi_odd_without_unit_four"]
        result["tested_no_even_triple"] = sum(no_even)
        result["tested_multi_odd_no_unit_four"] = no_four
        result["multi_odd"] = summary(direct_multi)
        results["rank_comparisons"].append(result)
    for coins, expected in [((1, 2, 8, 16, 29, 33), (5, 2, 3)),
                            ((1, 2, 4, 24, 41, 49, 57), (3, 2, 3))]:
        report = witness(coins)
        actual = tuple(report[k]["length"] for k in
                       ("projected_unit_run", "physical_even_run", "physical_unit_run"))
        assert actual == expected, (coins, actual, expected)
        results["sharp_witnesses"].append(report)
    results["inputs_sha256"] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in sorted(INPUT.iterdir()) if p.is_file()}
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
