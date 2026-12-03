"""Replay both exact implementations against their respective saved outputs."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
binary = Path(sys.argv[1]).resolve()
saved = json.loads((root / 'weighted-verification.json').read_text())
for weight, receipt in saved.items():
    name = 'maxima.txt' if weight == '1' else f'maxima-{weight}.txt'
    result = subprocess.run([str(binary),weight], input=(root/'parents.txt').read_bytes(),
                            capture_output=True, check=True)
    assert result.stdout == (root/name).read_bytes(), name
    audit = subprocess.check_output([sys.executable,'-B',str(root/'verify.py'),weight])
    assert json.loads(audit) == receipt, weight
