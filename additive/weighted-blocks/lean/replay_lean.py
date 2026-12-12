"""Verify the archived file hashes and print the Lean text with axiom queries."""
import hashlib
import json
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
receipt = json.loads((base / 'Prefix.json').read_text(encoding='utf-8'))
for filename, key in [('Prefix.lean', 'source_sha256'), ('Prefix.txt', 'frozen_sha256')]:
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
if set(queries) != {"#print axioms Prefix."+n for n in ("below_max","boolean_value","back","zero_return","finite_direct_summand")}:
    raise ValueError('Incomplete axiom inventory')
sys.stdout.buffer.write((base / 'Prefix.lean').read_bytes())
sys.stdout.buffer.write(('\n' + '\n'.join(queries) + '\n').encode('utf-8'))
