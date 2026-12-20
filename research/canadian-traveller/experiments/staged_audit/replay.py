"""Rebuild physical routes and independently rule out every cheaper alternative."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import time

from experiments.deadline_audit.run import export_map, sites_and_hashes
from experiments.shared_audit.reference import CACHE, DATA, ROOT, build, inputs, require, snapshot
from experiments.shared_audit.verify import parse, validate_index
from experiments.staged.catalog import (BUDGETS, HERE, baseline, catalog, compare_previous,
                                        pack, selected)

SRC = ROOT / 'experiments'
FLAGS = ('-std=c++17', '-O3', '-DNDEBUG', '-Wall', '-Wextra', '-Wpedantic', '-I', ROOT)
RAW = DATA / 'raw.txt'


def check_directory(work):
    require(not work.resolve().is_relative_to(HERE.resolve()),
            'use scratch space outside the results folder')


def save_receipt(target, data):
    """Check the reference first. Do not write through an alias to a frozen file."""
    check_directory(target)
    require(not target.is_symlink(), 'receipt target is a symlink')
    frozen = HERE / target.name
    if frozen.exists():
        require(data == frozen.read_bytes(), 'archive differs from replay ' + target.name)
    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as out:
        out.write(data)
    Path(out.name).replace(target)


def compile_cpp(source, destination):
    subprocess.run(['g++', *FLAGS, SRC / source, '-o', destination], check=True)


def stream_check(left, right, payload, folder):
    """Send large route witnesses through a pipe. Fail if either child fails."""
    with tempfile.TemporaryFile(dir=folder) as data, tempfile.TemporaryFile(dir=folder) as errors:
        data.write(payload.encode('ascii'))
        data.seek(0)
        with subprocess.Popen(left, stdin=data, stdout=subprocess.PIPE, stderr=errors) as p:
            try:
                with subprocess.Popen(right, stdin=p.stdout, stdout=subprocess.PIPE,
                                      stderr=errors) as q:
                    p.stdout.close()
                    response = q.communicate()[0]
            finally:
                p.stdout.close()
            code = p.wait()
            if code != 0 or q.returncode != 0:
                errors.seek(0)
                raise ValueError(f'failed pipeline ({code}, {q.returncode}) '
                                 + errors.read().decode('utf-8', errors='replace')[-2048:])
            return parse(response)


def check_inputs(work, cache):
    sites, _ = sites_and_hashes('original')
    graph, vertices = work / 'map.txt', work / 'vertices.txt'
    export_map('original', sites, graph, vertices)
    fixed = inputs(graph)
    summary = baseline()['index']
    require(snapshot(vertices) == summary['chains']['vertices_sha256'], 'wrong vertices')
    cache.mkdir(parents=True, exist_ok=True)
    index = cache / 'index.txt'
    info_path = cache / 'index.json'
    if not index.exists() and not info_path.exists():
        info = build(RAW, sites, index, export=fixed['exported'], verbose=True)
        info_path.write_text(json.dumps(dict(info, inputs=fixed), indent=2) + '\n')
    require(validate_index(cache, fixed) == summary, 'changed index')
    return index, graph, vertices


def sources():
    files = ['staged/forward.cpp', 'staged/catalog.py', 'staged_audit/replay.py',
             'staged_audit/reverse.cpp', 'shared_audit/index.hpp', 'shared_audit/verify.py',
             'interval_audit/map.hpp', 'interval_audit/interval.hpp',
             'deadline_audit/audit.hpp', 'deadline_audit/io.hpp', 'deadline_audit/run.py']
    return {f: snapshot(SRC / f) for f in files}


def suite(work, cache, folder=HERE):
    stamps = sources()
    index, graph, vertices = check_inputs(work, cache)
    for program in ['staged/forward', 'staged_audit/reverse']:
        compile_cpp(program + '.cpp', work / Path(program).name)
    tables, receipts = {}, {}
    for label, cap in BUDGETS.items():
        start = time.monotonic()
        path = folder / (label + '.jsonl.gz')
        initial = snapshot(path)
        head, table = catalog(label, folder)
        tables[label] = table
        result = stream_check([work / 'forward', index, 'prove'],
                              [work / 'reverse', graph, vertices, RAW],
                              head + pack(table), work)
        points = sum(map(len, table[2]))
        require(result['trips'] == 3660 and result['points'] == points and
                result['budget'] == cap and result['reports'] == len(selected(label)[1]),
                'incomplete route replay')
        require(snapshot(path) == initial, 'changed table')
        receipts[label] = dict(archive=initial, **result)
        print(label, round(time.monotonic() - start, 2), 'seconds', result, flush=True)

    prior = compare_previous(tables)
    require(validate_index(cache, inputs(graph)) == baseline()['index'] and
            snapshot(vertices) == baseline()['index']['chains']['vertices_sha256'] and
            sources() == stamps, 'changed replay inputs')
    return dict(sources=stamps, index=snapshot(index), comparisons=prior, tables=receipts)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', required=True, type=Path, help='disposable working directory')
    p.add_argument('--cache', type=Path, default=CACHE)
    args = p.parse_args()
    check_directory(args.out)
    args.out.mkdir(parents=True, exist_ok=True)
    receipt = suite(args.out, args.cache)
    target = args.out / 'frontiers.json'
    save_receipt(target, (json.dumps(receipt, indent=2, sort_keys=True) + '\n').encode())
    print('Verified all personal curves and witnesses.', flush=True)


if __name__ == '__main__':
    main()
