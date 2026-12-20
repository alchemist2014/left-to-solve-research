"""Verify a named local proof using the math workspace's isolated compiler.

The adapter performs no model calls. It uses the existing sanitizer, strict
lint and restricted compiler from leanloop.py. It also requires a dependency
report for every top-level theorem in the selected single-namespace source.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext","Classical.choice","Quot.sound"}


def inspect(code,stem):
    if not re.fullmatch("[A-Z][a-zA-Z0-9]*",stem):
        raise ValueError("invalid proof name")
    if re.findall(r"^namespace +(\S+)",code,re.M)!=[stem]:
        raise ValueError("expected one namespace matching the filename")
    names = re.findall(r"^theorem +([A-Za-z_][A-Za-z0-9_'.]*)(?=\s|:)",code,re.M)
    if not names or len(names)!=len(set(names)):
        raise ValueError("expected distinct theorem names")
    return [stem+"."+n for n in names]


def confirm(report,goals):
    if re.search(r"(^|\s)error[ :()]",report,re.M):
        raise ValueError("compiler error")
    result = {}
    for name in goals:
        pattern = ("'"+re.escape(name)+"' (?:depends on axioms: " +
                   r"\[([^\]]*)\]|does not depend on any axioms)")
        found = re.findall(pattern,report)
        if len(found)!=1:
            raise ValueError(f"expected one dependency report for {name}")
        required = {x.strip() for x in found[0].split(",") if x.strip()}
        if not required<=ALLOWED:
            raise ValueError(f"unexpected dependencies for {name}")
        result[name] = sorted(required)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("proof",type=str)
    args = cli.parse_args()
    if not re.fullmatch("[A-Z][a-zA-Z0-9]*",args.proof):
        raise ValueError("invalid proof name")
    src = HERE/(args.proof+".lean")
    if src.is_symlink():
        raise ValueError("expected local regular source")
    sys.path.insert(0,str(Path.home()/"math-research"/"scripts"))
    import leanloop
    source = src.read_bytes()
    code = leanloop.sanitize(source.decode())
    if code.encode()!=source:
        raise ValueError("noncanonical header or characters")
    errors = leanloop.lint(code,[])
    if errors:
        raise ValueError(errors)
    goals = inspect(code,args.proof)
    with TemporaryDirectory() as folder:
        path = Path(folder)/"proof.lean"
        path.write_text(code+"\n"+"".join(f"#print axioms {goal}\n" for goal in goals))
        # A single worker reduces peak memory inside the compiler sandbox.
        report = leanloop.compile_lean(path,180,threads=1)
        print(report.replace(str(path),src.name),end="")
    result = dict(source=src.name,sha256=sha256(source).hexdigest(),
                  toolchain=(leanloop.FC/"lean-toolchain").read_text().strip(),
                  dependencies=confirm(report,goals))
    if src.read_bytes()!=source:
        raise ValueError("source changed during verification")
    (HERE/(args.proof+".json")).write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("PASS",len(goals),"theorems")


if __name__=="__main__":
    main()
