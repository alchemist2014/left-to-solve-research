"""Constraint generation for reports shared by many independently assessed trips."""
from concurrent.futures import ThreadPoolExecutor
import json
import subprocess
from time import monotonic

from .master import solve,certify
from .model import Options,require


class Pool:
    """Each read-only C++ service retains target indices across batches."""
    def __init__(self,binary,export,sites,jobs):
        require(type(jobs) is int and 1<=jobs<=16,"invalid job count")
        self.procs=[]
        self.program=str(binary),str(export)
        self.lookup={t:i%jobs for i,t in enumerate(sites)}
        self.jobs=jobs

    def __enter__(self):
        self.threads=ThreadPoolExecutor(max_workers=self.jobs)
        try:
            for _ in range(self.jobs):
                self.procs.append(subprocess.Popen(self.program,stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,text=True,encoding="ascii",bufsize=1))
        except BaseException:
            self.close()
            raise
        return self

    def close(self):
        self.threads.shutdown(wait=True)
        failures=0
        for proc in self.procs:
            proc.stdin.close()
            proc.stdout.close()
            failures+=int(bool(proc.wait()))
        self.procs.clear()
        require(not failures,"C++ service failed")

    def __exit__(self,*exc):
        self.close()

    @staticmethod
    def submit(proc,commands,pay):
        def request(text):
            proc.stdin.write(text+"\n")
            row=proc.stdout.readline()
            require(bool(row),"incomplete response")
            return json.loads(row)
        if pay is not None:
            msg,n = pay
            require(request(msg)==n,"list not accepted")
        return [(i,request(text)) for i,text in commands]

    def prepare(self,cm,cap):
        msg="G "+str(-1 if cap is None else cap)+" "+" ".join(map(str,cm))
        jobs=[self.threads.submit(self.submit,p,[],(msg,len(cm))) for p in self.procs]
        for job in jobs:
            job.result()

    def extend(self,tasks,locked):
        """Retain tolls and charge unlocked chains a hypothetical extra price."""
        return self._batch([(t,f"M {s} {t} {unit} {len(items)} "+
                             " ".join(f"{a} {q} {w}" for a,q,w in items))
                            for s,t,unit,items in tasks],locked,"L")

    def _batch(self,items,paid,action="P"):
        pay=None if paid is None else (action+" "+str(len(paid))+" "+
                                        " ".join(map(str,sorted(paid))),len(paid))
        blocks=[[] for _ in self.procs]
        for i,(t,text) in enumerate(items):
            blocks[self.lookup[t]].append((i,text))
        futures=[self.threads.submit(self.submit,p,b,pay)
                 for p,b in zip(self.procs,blocks) if b]
        out=[None]*len(items)
        for f in futures:
            for i,row in f.result():
                out[i]=row
        require(None not in out,"missing records")
        return out

    def run(self,command,pairs,paid):
        require(command in ("F","C","R"),"wrong oracle query")
        return self._batch([(t,f"{command} {s} {t}") for s,t in pairs],paid)

    def events(self,paths):
        """Directed activation thresholds of previously checked clear paths."""
        return self._batch([(t,f"E {s} {t} {len(path)} "+" ".join(map(str,path)))
                            for s,t,path in paths],None)

    def weigh(self,tasks):
        """Each task specifies source, destination, bias and cumulative tolls."""
        return self._batch([(t,f"W {s} {t} {bias} {len(items)} "+
                             " ".join(f"{a} {q} {w}" for a,q,w in items))
                            for s,t,bias,items in tasks],None)

    def prices(self,paths):
        return self._batch([(t,f"B {s} {t} {len(path)} "+" ".join(map(str,path)))
                            for s,t,path in paths],None)


def record(cuts,new,seen):
    """Matching disjunctions need only one witnessing trip."""
    for s,t,body in new:
        key=tuple(map(tuple,body))
        if key not in seen:
            cuts.append([s,t,body])
            seen.add(key)


def discover(pool,table,pairs,cap,cuts,*,max_rounds=1000,chunk=96,persist=None):
    """Solve a restricted cover, separate failures, and recheck the full panel.

    Pairs are in deterministic priority order. Reuse a *feasible* witness for
    search only while all its late positions remain covered. Always reprice at
    the end. The caller can pass learned clauses from any other disclosure size.
    """
    begin=monotonic()
    seen={tuple(map(tuple,b)) for s,t,b in cuts}
    saved={}
    for turn in range(max_rounds):
        system=Options(table,[r[2] for r in cuts],cap)
        plan=solve(system)
        paid=table.ids(plan,cap)
        todo=[p for p in pairs if p not in saved or not saved[p]<=paid]
        violated=[]
        if todo:
            # Do the high-price trips first. Stop after a productive batch.
            for j in range(0,len(todo),chunk):
                group=todo[j:j+chunk]
                passed=[]
                for (s,t),(d,w,path) in zip(group,pool.run("F",group,paid)):
                    if w<0:
                        violated.append((s,t))
                    else:
                        passed.append((s,t,path))
                for (s,t,_),(_,_,ids) in zip(passed,pool.prices(passed)):
                    saved[s,t]=frozenset(ids)
                    require(saved[s,t]<=paid,"invalid cached route")
                if len(violated)>=max(1,chunk//12):
                    break
        print("separate",cap,turn,len(cuts),len(plan),len(todo),len(violated),
              round(monotonic()-begin,2),flush=True)
        if not violated:
            answer=pool.run("F",pairs,paid)
            require(all(0<d<=w<=2*d and path for d,w,path in answer),
                    "final solution not universal")
            proof=certify(system,len(plan))
            return plan,[[s,t,*a] for (s,t),a in zip(pairs,answer)],proof
        new=pool.run("R" if turn%2 else "C",violated,paid)
        require(all(new),"failed trip not separated")
        before=len(cuts)
        record(cuts,new,seen)
        require(len(cuts)>before,"no progress")
        if persist:
            persist(cuts)
    raise RuntimeError("increase the discovery round limit")
