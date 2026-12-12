"""Assemble the recorded Lean sources on standard output without running Lean."""
from pathlib import Path
import hashlib
import json
import re
import sys

root = Path(__file__).resolve().parent
record = json.loads((root / 'LeanReplay.json').read_text(encoding='utf-8'))
sources = [
    'lean/ShiftTenSharp.lean',
    'lean/kernel/PairedProjection.lean',
    'four/lean-spacing/GapEquality.lean',
    'four/lean-pairing/EvenSubsetStarts.lean',
    'narrow/NarrowRigidity.lean',
]
if set(sources) != set(record['sources_sha256']):
    raise ValueError('Source list changed')
intro = b'import Mathlib\n'
joined = intro
for filename in sources:
    data = (root / filename).read_bytes()
    if hashlib.sha256(data).hexdigest() != record['sources_sha256'][filename]:
        raise ValueError('Source changed: ' + filename)
    if not data.startswith(intro):
        raise ValueError('Unexpected imports in ' + filename)
    joined += b'\n' + data[len(intro):]
if hashlib.sha256(joined).hexdigest() != record['combined_sha256']:
    raise ValueError('Combined source changed')
names = record['axioms']
if len(names) != 110 or any(not re.fullmatch('[A-Za-z0-9_.]+', n) for n in names):
    raise ValueError('Invalid theorem list')
reports = ''.join('#print axioms ' + name + '\n' for name in names)
proof = joined.replace(b'import Mathlib\n\n', intro, 1)
compiled = proof + b'\n' + reports.encode('ascii')
if hashlib.sha256(compiled).hexdigest() != record['compiled_input_sha256']:
    raise ValueError('Compiler input changed')
sys.stdout.buffer.write(compiled)
