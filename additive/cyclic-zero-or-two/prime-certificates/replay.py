"""Compile in an isolated namespace, then stream an UNSAT proof to a separate verifier."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def sandbox(bindings):
    cmd = ['nice', '-n', '19', 'bwrap', '--unshare-all', '--die-with-parent',
           '--new-session', '--clearenv', '--dir', '/work']
    for item in ['/usr', '/bin', '/lib', '/lib64']:
        cmd += ['--ro-bind', item, item]
    cmd += ['--proc', '/proc', '--dev', '/dev', '--tmpfs', '/tmp',
            '--setenv', 'PATH', '/usr/bin:/bin', '--setenv', 'HOME', '/tmp']
    return cmd + bindings


def run(primes, secs):
    expected = {row['p']: row for row in json.loads((ROOT / 'certificates.json').read_text())}
    with tempfile.TemporaryDirectory() as tmp:
        build = sandbox(['--ro-bind', str(ROOT), '/src', '--bind', tmp, '/work'])
        for name in ('search', 'verify', 'verify_scalar'):
            subprocess.run(build + ['/usr/bin/g++', '-O3', '-march=native',
                           '/src/'+name+'.cpp', '-o', '/work/'+name], check=True)
        results = []
        for p in primes:
            cap = max(k for k in range(2, p+1) if k*(k-1)<=3*(p-1)
                      and k*(k+1)<=4*p and k%4 in (0, 3))
            if p>=128 or cap>=30:
                raise ValueError("outside verifier implementation range")
            prefix = sandbox(['--ro-bind', tmp, '/work']) + [
                '/usr/bin/time','-f','cpu_user=%U cpu_system=%S elapsed=%e',
                '/usr/bin/prlimit', '--as=300000000', '--cpu='+str(secs)]
            producer = subprocess.Popen(prefix+['/work/search',str(p),str(cap),'proof'],
                                        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            checker_name='verify_scalar' if p<=107 else 'verify'
            checker = subprocess.Popen(prefix+['/work/'+checker_name,str(p),str(cap)],
                                       stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE)
            stream_hash = hashlib.sha256()
            total = 0
            try:
                for chunk in iter(lambda:producer.stdout.read(1<<16), b''):
                    stream_hash.update(chunk)
                    total += len(chunk)
                    checker.stdin.write(chunk)
                checker.stdin.close()
                checker.stdin = None
                out, checked = checker.communicate()
                _, gen = producer.communicate()
                if producer.returncode or checker.returncode:
                    raise RuntimeError((producer.returncode,checker.returncode,gen,checked))
            finally:
                for child in [producer, checker]:
                    if child.poll() is None:
                        child.kill()
                    child.wait()
            record = dict(prime=p, cap=cap, bytes=total, sha256=stream_hash.hexdigest(),
                          generator=gen.decode().splitlines(), verifier=out.decode().strip(),
                          verifier_timing=checked.decode().strip())
            saved = expected[p]
            histogram = next(line for line in gen.decode().splitlines() if line.startswith('by_size '))
            nodes = [int(value) for value in histogram.split()[1:]]
            if (cap != saved['k_cap'] or total != saved['certificate_bytes']
                    or record['sha256'] != saved['sha256'] or nodes != saved['nodes_by_size_3_up']
                    or record['verifier'] != f'verified p={p} cap={cap} nodes={total}'):
                raise ValueError(f'Regenerated certificate differs at p={p}')
            results.append(record)
            print(json.dumps(record),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('primes',type=int,nargs='+')
    parser.add_argument('--cpu-per-binary',type=int,default=180)
    args=parser.parse_args()
    run(args.primes,args.cpu_per_binary)
