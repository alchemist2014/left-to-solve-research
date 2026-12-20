"""Bind both map views, parity evidence and the independent reachability audit."""
from hashlib import sha256
import json

from ctp.certified import MODES
from .advance_replay import raw_mapping
from .certificates import prior_inputs, shared
from .raw import digest
from .run_study import check_manifest
from .study import ROOT, LOCAL
from .summarize import require


def match_oracle(data,oracle,archive,manifest):
    require(oracle.get("archive")==archive and oracle.get("replay_manifest")==manifest,
            "wrong source for independent reachability audit")
    counts = oracle.get("cases",{})
    require(set(counts)==set(data),"different scenarios")
    for name,r in data.items():
        require(counts[name].get("optima")==r["pairs"]
                and counts[name].get("stranded",0)==r["arms"]["local"]["stranded"],
                "different reachability outcomes")


def replay_manifest(root,sites,expected,runner=None):
    """Bind the runner and each destination to the bytes actually validated."""
    contents = (root/"manifest.json").read_bytes()
    doc = json.loads(contents)
    value = doc.get("runner")
    require(isinstance(value,str) and len(value)==64 and
            all(c in "0123456789abcdef" for c in value) and
            (runner is None or runner==value),"runner digest")
    for key,v in expected.items():
        require(key in doc and doc[key]==v,f"incorrect replay {key}")
    paths = [root/f"{t}.jsonl.gz" for t in sites]
    require(doc.get("targets")=={p.name:digest(p) for p in paths},"target digests")
    return sha256(contents).hexdigest(),value


def load():
    sites,cases,_,base = prior_inputs()
    n = len(sites)*(len(sites)-1)*len(cases)
    small = (ROOT/"results"/"certified.json").read_bytes()
    large = (ROOT/"results"/"certified-original.json").read_bytes()
    ref = digest(LOCAL/"certified.jsonl.gz")
    m = check_manifest(LOCAL/"certified-manifest.json",
                       dict(**base,results=ref,summary=sha256(small).hexdigest(),
                            rows=n,logical_runs=n*len(MODES)))
    mirror = dict(**shared(sites,cases,base["inputs"]),view="compressed",
                  graph=digest(LOCAL/"mixed.txt"),mapping=None,reference=ref,
                  reference_manifest=m,rows=n,logical_runs=n*len(MODES),
                  physical_calls=n*len(MODES))
    source,mapping = raw_mapping(LOCAL)
    archive = digest(LOCAL/"certified-original.jsonl.gz")
    raw = dict(**shared(sites,source["cases"],base["inputs"]),view="original",
               results=archive,graph=digest(LOCAL/"raw.txt"),mapping=mapping,
               reference=digest(LOCAL/"original.jsonl.gz"),
               reference_manifest=digest(LOCAL/"original"/"manifest.json"),
               summary=sha256(large).hexdigest(),rows=n,logical_runs=n*len(MODES))
    manifest,runner = replay_manifest(LOCAL/"certified-original",sites,raw)
    replay_manifest(LOCAL/"certified-mirror",sites,mirror,runner)
    a,b = json.loads(small),json.loads(large)
    oracle = json.loads((ROOT.parent/"checks"/"results"/"raw_certified.json").read_bytes())
    match_oracle(b,oracle,archive,manifest)
    require(set(a)==set(b)==set(cases),"scenario mismatch")
    return a["pool50"]["arms"],b["pool50"]["arms"]


def table(a,b):
    labels = ("Full route","Next unavoidable","Quarter","Double","Shortest with checks",
              "Surcharge with checks","Surcharge only")
    for name,mode in zip(labels,MODES,strict=True):
        x,y = a[mode],b[mode]
        fields = [name,f"{x['queries_mean']:.1f}",f"{x['mean']:.4f}",
                  f"{y['queries_mean']:.1f}",str(y["queries_p95"]),f"{y['mean']:.4f}"]
        yield " & ".join(fields) + r" \\"


if __name__=="__main__":
    text = "\n".join(table(*load()))+"\n"
    (ROOT.parent/"paper"/"continuation-table.tex").write_text(text)
