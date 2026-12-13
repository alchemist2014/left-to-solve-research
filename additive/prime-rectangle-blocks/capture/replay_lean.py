"""Verify the source and header digests and print the source with axiom queries."""
import hashlib
import json
from pathlib import Path
import sys

base = Path(__file__).resolve().parent
receipt = json.loads((base / 'Capture.json').read_text(encoding='utf-8'))
for name, key in [('Capture.lean', 'source_sha256'), ('Capture.txt', 'frozen_sha256')]:
    if hashlib.sha256((base / name).read_bytes()).hexdigest() != receipt[key]:
        raise ValueError('Digest mismatch for ' + name)
goals = ['Capture.multiple', 'Capture.minimal', 'Capture.triangle', 'Capture.capture', 'Capture.ratio']
if set(receipt['theorem_axioms']) != set(goals) or receipt['warnings'] or receipt['errors']:
    raise ValueError('Incomplete theorem inventory or unsuccessful check')
for names in receipt['theorem_axioms'].values():
    if not set(names).issubset({'Classical.choice', 'propext', 'Quot.sound'}):
        raise ValueError('Unexpected axiom')
sys.stdout.buffer.write((base / 'Capture.lean').read_bytes())
sys.stdout.write('\n' + ''.join('#print axioms ' + g + '\n' for g in goals))
