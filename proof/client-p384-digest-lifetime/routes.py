"""Observe scratch calls inside the original checked arithmetic executions."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
from unittest.mock import patch

SERVICES = {"BN_CTX_start","BN_CTX_get","BN_CTX_end"}
DRIVERS = set()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def load(path):
    DRIVERS.add(path.resolve())
    sys.path.insert(0,str(path.parent))
    spec = importlib.util.spec_from_file_location("lifetime_"+path.parent.name.replace("-","_"),path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def outer(root, elf, solver):
    chk = load(root/"proof/client-p384-inverse/check.py")
    import routing
    src = chk.linked(elf.read_bytes())
    ops = {}
    for name in (routing.INV,routing.EXP,*routing.INNER):
        ops.update(routing.disassemble(*src[name]))
    class Seen(routing.Run):
        def call(self,target):
            name = self.names[target]
            if not self.nested and name in SERVICES | {routing.EXP,"BN_CTX_free"}:
                self.observed.append([name,hex(self.get("x30")-4)])
            old = self.nested
            self.nested |= name == routing.EXP
            try:
                super().call(target)
            finally:
                self.nested = old
        def memory(self,p,n,value=None):
            if value is not None:
                self.written.add(p.region)
            return super().memory(p,n,value)
    profiles = []
    for flag in (0,4):
        vm = Seen(ops,src,chk.N,0,None,True,flag)
        vm.observed, vm.nested, vm.written = [], False, set()
        vm.verify()
        require(vm.written == {"stack","e","e-limbs"},"inverse exponent construction write regions")
        profiles.append(vm.observed)
    require(profiles[0] == profiles[1],"order flags changed successful context route")
    return dict(events=profiles[0], native_store_regions=["exponent descriptor","exponent limbs","stack"])


def window(root, elf, solver):
    chk = load(root/"proof/client-p384-inverse-window/check.py")
    import schedule
    src,rom = chk.linked(elf.read_bytes())
    ops = chk.code(src)
    class Seen(schedule.Runner):
        def call_routine(self,pc,name):
            if not self.failing:
                if name in SERVICES | {schedule.TO,schedule.FROM}:
                    self.observed.append([name,hex(pc)])
                if name == schedule.CORE:
                    args = [self.get(f"x{i}") for i in range(3)]
                    require(all(self.powerbuf <= b and b+48 <= self.powerbuf+1792 for b in args),
                            "core operands outside local stack table")
                    self.cores += 1
            return super().call_routine(pc,name)
    traces = []
    for alignment in (0,16,32,48):
        vm = Seen(ops,src,chk.N,rom,alignment)
        vm.observed, vm.cores = [],0
        result = vm.verify()
        require(vm.cores == result["six_word_core_calls"] == 486, "six-word native product schedule")
        traces.append(vm.observed)
    require(all(t == traces[0] for t in traces), "stack alignment changed context calls")
    return dict(events=traces[0], cores_with_stack_only_outputs=486,
                stack_alignments=[0,16,32,48],private_table_bytes=1792)


def observed_machine(base, by_pc, history):
    class Seen(base):
        def step(self,pc,hook):
            def record(vm,callee):
                name = by_pc.get(callee)
                if name in SERVICES:
                    history.append([name,hex(pc)])
                return hook(vm,callee)
            return super().step(pc,record)
    return Seen


def encoding(root, elf, solver):
    chk = load(root/"proof/client-p384-mont-encode/check_encode.py")
    import encode
    with patch.object(chk.base,"FUNCS",chk.SYMS):
        bound,code = chk.base.linked(elf)
    pcs = chk.PCs(bound)
    records = {}
    for width in range(1,7):
        events = []
        with patch.object(encode,"EncodeMachine",observed_machine(encode.EncodeMachine,pcs.by_pc,events)):
            result = encode.encode(solver,code,pcs,chk.N,width,chk.FIXED,"separate")
        require([x[0] for x in events] == [n for n in result["events"] if n in SERVICES],
                "conversion helper call labels")
        records[str(width)] = dict(events=events,route=result["route"])
    return records


def decoding(root, elf, solver):
    chk = load(root/"proof/client-p384-mont-decode/check_decode.py")
    import decode_paths as paths
    with patch.object(chk.base,"FUNCS",chk.SYMBOLS):
        bound,code = chk.base.linked(elf)
    pcs = {name:int(e["pc"],16) for name,e in bound.items()}
    history = []
    with patch.object(paths,"DecodeMachine",observed_machine(paths.DecodeMachine,{v:k for k,v in pcs.items()},history)):
        paths.wrapper(code,pcs,"bn_from_mont_fixed_top",False,"success")
    return dict(events=history)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("part",choices=["outer","window","encoding","decoding"])
    p.add_argument("root",type=Path); p.add_argument("elf",type=Path); p.add_argument("solver",type=Path)
    a = p.parse_args()
    value = globals()[a.part](a.root,a.elf,a.solver)
    used = {}
    for path in DRIVERS:
        used[path.relative_to(a.root).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    for mod in tuple(sys.modules.values()):
        file = getattr(mod,"__file__",None)
        if file and file.endswith(".py") and Path(file).resolve().is_relative_to(a.root):
            path=Path(file).resolve()
            used[path.relative_to(a.root).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    llvm = None
    if a.part in ("outer","window"):
        images = {Path(line.split()[-1]).resolve() for line in Path("/proc/self/maps").read_text().splitlines()
                  if "/libLLVM.so.19.1" in line}
        require(len(images)==1,"actual LLVM 19 disassembler library")
        [library]=images
        with library.open("rb") as stream:
            llvm=hashlib.file_digest(stream,"sha256").hexdigest()
    print(json.dumps(dict(result=value,inputs=used,llvm=llvm),sort_keys=True))

if __name__ == "__main__":
    main()
