"""Regenerate the paper's primary-scenario table from the four run summaries."""
import json
from hashlib import sha256

from .study import ROOT
from .advance import ARMS, LENGTH


def load(name):
    if name not in ("advance","original","length","original-length"):
        raise ValueError("unknown summary")
    path = ROOT/"local"
    raw = name.startswith("original")
    record = path/name/"manifest.json" if raw else path/(name+"-manifest.json")
    meta = json.loads(record.read_bytes())
    labels = LENGTH if "length" in name else ARMS
    if meta.get("view") != ("original" if raw else "compressed"):
        raise ValueError(f"view mismatch for {name}")
    if meta.get("arms") != list(labels):
        raise ValueError(f"arms mismatch for {name}")
    if raw:
        ref = path/("length-manifest.json" if "length" in name else "advance-manifest.json")
        if sha256(ref.read_bytes()).hexdigest() != meta.get("reference_manifest"):
            raise ValueError(f"reference mismatch for {name}")
    contents = (ROOT/"results"/(name+".json")).read_bytes()
    if sha256(contents).hexdigest() != meta.get("summary"):
        raise ValueError(f"summary digest mismatch for {name}")
    arms = json.loads(contents)["pool50"]["arms"]
    if set(arms) != set(labels):
        raise ValueError(f"arms mismatch in summary for {name}")
    return arms


def table():
    a,b,c,d = [load(p) for p in ("advance","original","length","original-length")]
    if not (a["shortest-local"] == c["shortest-local"] and
            b["shortest-local"] == d["shortest-local"]):
        raise ValueError("baseline mismatch")
    for label,key in (("Shortest","shortest-local"), ("Shortest with checks","shortest-advance"),
                      ("1 km per critical step","penalty-local"),("Fewest critical steps","fewest-local"),
                      (r"$\lambda=1/4$","quarter"), (r"$\lambda=1$","unit"),
                      (r"$\lambda=4$","four")):
        x,y = (a[key],b[key]) if key in a else (c[key],d[key])
        fields = [label,str(x["stranded"]),f"{x['mean']:.4f}",
                  str(y["stranded"]),f"{y['mean']:.4f}"]
        yield " & ".join(fields) + r" \\"


if __name__=="__main__":
    (ROOT.parent/"paper"/"directed-table.tex").write_text("\n".join(table())+"\n")
