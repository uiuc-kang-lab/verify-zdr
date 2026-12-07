"""Isolated replay of successful imports, failing growth, and physical width."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

root,elf,solver=map(Path,sys.argv[1:4])
article=root/"proof/client-p384-import"
sys.path.insert(0,str(article))
spec=importlib.util.spec_from_file_location("frozen_import",article/"check.py")
prior=importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)
from machine import Machine, Ptr


def require(ok,why):
    if not ok: raise ValueError(why)


class FailedGrowth(Machine):
    def call(self,target):
        name=self.targets[target]
        require(name=="bn_expand2" and self.get("x0")==Ptr("bn") and self.get("w1")==self.limbs,
                "failing expansion arguments")
        self.calls.append(name)
        for i in range(19):
            self.r[f"x{i}"]=f"clobber_failed_{i}"
        self.flags=None
        self.r["x0"]=0

    def failure(self):
        original={k:v for k,v in self.mem.items() if k[0]=="bn"}
        pc=0x3a690c
        for _ in range(700):
            pc=self.step(pc)
            if pc is None: break
        require(pc is None and self.get("x0")==0 and self.get("sp")==Ptr("stack",96),"null import return")
        require(all(self.get(f"x{i}")==f"saved{i}" for i in range(19,31)),"failing import ABI")
        require(not self.stores and all(self.mem[k]==v for k,v in original.items()),"borrowed object changed")
        require(self.calls==["bn_expand2"] and self.reads==list(range(self.k+1)),"failure schedule")
        declarations=[f"(declare-const b{i} (_ BitVec 8))" for i in range(48)]
        declarations += [f"(declare-const {v} (_ BitVec 64))" for v in ("prior_top","capacity","prior_neg")]
        return "\n".join(["(push)",*declarations,*self.s.defs,*[f"(assert {p})" for p in self.s.assumptions],
                          "(check-sat)",f"(assert (not (and {' '.join(self.s.goals)})))","(check-sat)","(pop)"])


def word_width_goal(m):
    v="b47"
    for i in reversed(range(47)): v=f"(concat b{i} {v})"
    width=m.limbs
    if width==0:
        return f"(= {v} (_ bv0 384))"
    low=f"(bvuge {v} (_ bv{1<<(64*(width-1))} 384))"
    if width==6: return low
    return f"(and {low} (bvult {v} (_ bv{1<<(64*width)} 384)))"


source,targets=prior.linked(elf.read_bytes())
program=prior.program(source)
prior.partition(solver)
results={}
for mode in ("reuse","grow","null_growth"):
    cases=[]
    for k in range(48 if mode=="null_growth" else 49):
        if mode=="null_growth":
            m=FailedGrowth(program,targets,k,"grow")
            cases.append(m.failure())
        else:
            m=Machine(program,targets,k,mode)
            m.s.goals.append(word_width_goal(m))
            cases.append(m.run())
    prior.solve(solver,"\n".join(cases),["sat","unsat"]*len(cases))
    results[mode]=len(cases)
sources={}
for module in tuple(sys.modules.values()):
    file=getattr(module,"__file__",None)
    if file and file.endswith(".py"):
        path=Path(file).resolve()
        if path.is_relative_to(root):
            sources[path.relative_to(root).as_posix()]=hashlib.sha256(path.read_bytes()).hexdigest()
sources["proof/client-p384-import/check.py"]=hashlib.sha256((article/"check.py").read_bytes()).hexdigest()
print(json.dumps(dict(classes=results,inputs=sources)))
