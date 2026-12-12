"""Verify the archived file hashes and print the Lean text with axiom queries."""
import hashlib
import json
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
receipt = json.loads((base / 'SingleOmission.json').read_text(encoding='utf-8'))
for filename, key in [('SingleOmission.lean', 'source_sha256'), ('SingleOmission.txt', 'frozen_sha256')]:
    data = (base / filename).read_bytes()
    if hashlib.sha256(data).hexdigest() != receipt[key]:
        raise ValueError('Digest mismatch for ' + filename)
queries = []
for name, axioms in receipt['theorem_axioms'].items():
    if not re.fullmatch(r'[A-Za-z0-9_.]+', name):
        raise ValueError(name)
    if not set(axioms).issubset({'Classical.choice', 'propext', 'Quot.sound'}):
        raise ValueError('Unexpected axiom for ' + name)
    queries.append('#print axioms ' + name)
if len(queries) != 4 or '#print axioms SingleOmission.single_impossible' not in queries:
    raise ValueError('Incomplete axiom inventory')
sys.stdout.buffer.write((base / 'SingleOmission.lean').read_bytes())
sys.stdout.buffer.write(('\n' + '\n'.join(queries) + '\n').encode('utf-8'))
