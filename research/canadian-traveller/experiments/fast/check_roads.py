"""Optional throughput and replay check on the locally prepared road graph."""

import argparse
from csv import DictReader
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter

from ctp.graph import Graph
from ctp.sim import Action, audit
from .test_fast import RUNNER, graph_text, reference, replay_splitmix, request


def rows(name):
    path = Path(__file__).resolve().parents[1] / "roads" / "local" / f"{name}.tsv"
    with path.open(encoding="utf-8") as stream:
        yield from DictReader(stream, delimiter="\t")


def run(per_pair, sample):
    g = Graph(sum(1 for _ in rows("nodes")),
              ((int(e["u"]), int(e["v"]), int(e["cm"])) for e in rows("edges")))
    sites = sorted({int(item["node"]) for item in rows("hospitals")})
    blocked = tuple(sorted({int(r["edge100"]) for r in rows("reports")} - {-1}))
    # Connectivity screening belongs to the offline harness.
    hidden = set(blocked)
    seen = {sites[0]}
    stack = [sites[0]]
    while stack:
        for v, _, e in g.adj[stack.pop()]:
            if e not in hidden and v not in seen:
                seen.add(v)
                stack.append(v)
    if not seen.issuperset(sites):
        raise ValueError("unexpected disconnected hospital sites")
    pairs = list(permutations(sites, 2))
    count = len(pairs) * per_pair

    def case(i):
        return (*pairs[i // per_pair], len(blocked), i, blocked)

    sample = min(sample, count)
    indices = [i * count // sample for i in range(sample)]
    with tempfile.TemporaryDirectory(dir=RUNNER.parent) as scratch:
        graph = Path(scratch, "graph.txt")
        graph.write_text(graph_text(g))
        with tempfile.TemporaryFile(dir=scratch, mode="w+") as source:
            for i in range(count):
                source.write(request(i, *case(i)))
            source.seek(0)
            start = perf_counter()
            result = subprocess.run([RUNNER, graph], stdin=source, text=True,
                                    stdout=subprocess.PIPE, check=True)
            elapsed = perf_counter() - start
        lines = result.stdout.splitlines()
        if len(lines) != count:
            raise ValueError("incomplete output")
        for i, line in enumerate(lines):
            ident, cost, nblocked, steps = map(int, line.split(" "))
            if ident != i or cost <= 0 or not 0 <= nblocked <= len(blocked) or steps <= nblocked:
                raise ValueError(f"invalid output at request {i}")
        print(f"{count} requests in {elapsed:.3f} s ({count/elapsed:.1f}/s)", flush=True)
        subset = "".join(request(i, *case(i)) for i in indices)
        traces = subprocess.run([RUNNER, graph, "--trace"], input=subset, text=True,
                                stdout=subprocess.PIPE, check=True).stdout.splitlines()
        for i, line in zip(indices, traces, strict=True):
            s, t, k, seed, failed = case(i)
            fields = line.split(" ")
            log = [Action(abs(a) - 1, a > 0) for a in map(int, fields[4:])]
            world = reference(g, *case(i))
            if " ".join(fields[:4]) != lines[i] or log != world.log:
                raise ValueError(f"trace mismatch at request {i}")
            if list(map(int, fields[1:4])) != [world.length, sum(not a.open for a in log), len(log)]:
                raise ValueError(f"summary mismatch at request {i}")
            for actions in (world.log, log):
                if audit(g, s, t, failed, actions) != world.length:
                    raise ValueError(f"cost mismatch at request {i}")
                replay_splitmix(g, s, t, k, seed, actions)
        print(f"{len(indices)} sampled traces matched Python and passed audit and replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--per-pair", type=int, default=16)
    parser.add_argument("--sample", type=int, default=16)
    args = parser.parse_args()
    if args.per_pair < 1 or args.sample < 1:
        parser.error("expected positive counts")
    run(args.per_pair, args.sample)
