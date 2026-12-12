"""Rebuild two Lean inputs from pinned sources. No downloads or code execution."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
from unicodedata import normalize

PROOF = 'a3da2657936c09219c77f53414172a2fe1474fea5a952d9207f11153835a0d97'
PROBLEM = '7e567c390a1d548c5e7a39ee9abe50351ccc342531b1fba4dd1eeef5def41e20'
OUTPUTS = {
    'Core.lean': 'e1c309b1699cff88b34f92595a20126f0ad4780680f4f10d7e86d04284f5e387',
    'Limit.lean': '0015b1050796ed3cfcc4332c078bdeef4bfcd20190f96ac2135ed10c495926b2',
}
LIMIT = """
theorem ratio_tends_to_infinity :
    Tendsto (fun n : ℕ => (Erdos642.maxEdges n : ℝ) / (n : ℝ)) atTop atTop :=
  tendsto_maxEdges_div_atTop_core ih_all (fun _ _ hr hb hp _ => chordLight_of_hasPathBound hr hb hp)
"""


def read_pinned(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"Unexpected SHA-256 for {path}")
    return data.decode('utf-8')


def reconstruct(proof, problem):
    start = problem.index('def CyclesHaveMoreVerticesThanChords')
    defs = problem[start:problem.index('/--\nLet $f(n)$', start)].strip()
    target = '(fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))'
    if f'theorem erdos_642 :\n    {target} := by' not in problem:
        raise SystemExit('Unexpected statement')
    explicit = target.replace('maxEdges', 'Erdos642.maxEdges')
    body = proof[proof.index('open Filter'):]
    body = body.replace('type_of% @Erdos642.erdos_642', explicit)
    body = body.replace('hrun_fin', 'hrunFin').replace('-- Item metadata', '-- Item information')
    # The isolated verifier required Classical scope at the declaration level.
    blocks = body.split('\n\n')
    for i, block in enumerate(blocks):
        if '  open scoped Classical in' in block:
            if not block.startswith(('private def ', 'private theorem ')):
                raise SystemExit('Unexpected scope directive')
            blocks[i] = 'open scoped Classical in\n' + block.replace('  open scoped Classical in', '')
    text = f'import Mathlib\nopen Filter\nnamespace Erdos642\n{defs}\nend Erdos642\n'
    text += '\n\n'.join(blocks) + '\n#print axioms OMA.disproof\n'
    text = normalize('NFC', text).replace('\r', '')
    text = re.sub(r'[\u00a0\u2000-\u200f\u2028\u2029\ufeff]', ' ', text)
    end = '\nend Erdos642Proof'
    limit = text.replace(end, LIMIT + end) + '#print axioms Erdos642Proof.ratio_tends_to_infinity\n'
    return {'Core.lean': text.encode('utf-8'), 'Limit.lean': limit.encode('utf-8')}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proof', type=Path)
    parser.add_argument('problem', type=Path)
    parser.add_argument('--output', type=Path, help='create a new directory for the two files')
    args = parser.parse_args()
    files = reconstruct(read_pinned(args.proof, PROOF), read_pinned(args.problem, PROBLEM))
    for name, expected in OUTPUTS.items():
        if sha256(files[name]).hexdigest() != expected:
            raise SystemExit(f"Reconstruction mismatch for {name}")
        print(expected, name, sep='  ')
    if args.output is not None:
        args.output.mkdir(exist_ok=False)
        for name, data in files.items():
            with (args.output / name).open('xb') as out:
                out.write(data)


if __name__ == '__main__':
    main()
