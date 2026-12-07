#!/usr/bin/env python3
"""Verify the successful native P-384 inversion's use of the caller's scratch pool."""
import argparse
import hashlib
import inspect
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
LEAF=Path("proof/client-p384-digest-lifetime")
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
LLVM="3523f50f635d2a1ea47518a392451f2854b92823ceaf1345fb806099dd1a3b8a"
PARENTS={
    "proof/client-p384-signature-input/evidence.json":"0e9163ccb4c4c55a6e8771cb1f2ba7b120f67184159596819bfb8207802ef70a",
    "proof/client-p384-context-pool/evidence.json":"0d6d4586db378f9237b0f2fb1e43115106d32cc91cdd98ee3b13324e6d05fffd",
    "proof/client-p384-inverse/evidence.json":"d91f4ebad7a471d4146266d43d1ebe5c998e5ad4fb950f4dbcbf239f6239d249",
    "proof/client-p384-inverse-window/evidence.json":"bfcd6716eb518d782d101b9a1660bff13aa047e2dcae7430912eb046c73a542e",
    "proof/client-p384-mont-encode/evidence.json":"718e504c2013516498acbfb713b5283ab6bc61ed04cb75936824707c386c294f",
    "proof/client-p384-mont-decode/evidence.json":"5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57",
    "proof/client-p384-mont-product/evidence.json":"d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e",
    "proof/client-p384-blind-growth/evidence.json":"aa74ef4c1893559fa6ca093a82ada2b17320fca246a5d528457f097acf694af0",
    "proof/client-p384/scalar-evidence.json":"5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998",
    "proof/client-p384-order/evidence.json":"155e81afa8796e3cc5410f3ca2d7dd6985ec4d0ba5eb7dce312ca79b80a67882",
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def require(ok,why):
    if not ok:raise ValueError(why)


def routes_from_source(root,args):
    inputs={}; routes={}
    for part in ("outer","window","encoding","decoding"):
        # These historical interpreters each use a different module named
        # machine.py. Import each from its own original environment.
        env=os.environ.copy()
        env["PYTHONPATH"]=os.pathsep.join(entry for entry in env.get("PYTHONPATH","").split(os.pathsep)
                                        if entry and not Path(entry).resolve().is_relative_to(root)
                                        and not Path(entry).resolve().is_relative_to(HERE.parent))
        run=subprocess.run([sys.executable,"-B",HERE/"routes.py",part,root,args.elf,args.solver],
                           env=env,check=True,capture_output=True,text=True)
        doc=json.loads(run.stdout)
        if part in ("outer","window"):
            require(doc["llvm"]==LLVM,"different LLVM disassembler")
        inputs.update(doc["inputs"]);routes[part]=doc["result"]
    return routes,inputs


def changed(image,pc,old,new,segments):
    [off]=[o+pc-a for a,_,o,n,flag in segments if flag==5 and a<=pc<a+n]
    require(struct.unpack_from("<I",image,off)[0]==old,"control source bytes")
    result=bytearray(image)
    struct.pack_into("<I",result,off,new)
    return bytes(result)


def controls(image,short,order,solver):
    from execution import Slice
    from frames import context,caller,frames_written
    segments=Slice(image,0x3cbba4).segments
    tests=(
        ("borrow_stride",0x3a30dc,0x52800308,0x52800188,lambda b:context(b,short),"context touched"),
        ("lost_saved_count",0x3a2ee4,0xb8285a76,0xb8285a7f,lambda b:context(b,short),"new saved use count"),
        ("inverse_overwrites_digest",0x3cbbac,0xaa1a03e1,0xaa1803e1,lambda b:caller(b,order,0,True),"x1 at"),
        ("digest_pointer_substitution",0x3cbbec,0xaa1803e2,0xaa1a03e2,lambda b:caller(b,order,0,True),"x2 at"),
    )
    out={}
    for name,pc,old,new,operation,message in tests:
        try:operation(changed(image,pc,old,new,segments))
        except ValueError as e:require(str(e).startswith(message),"wrong control outcome: "+str(e)[:160])
        else:raise ValueError("accepted "+name)
        out[name]=dict(pc=hex(pc),failed_claim=message)
    try:frames_written(solver,wrong=True)
    except ValueError as e:require(str(e)=="write interval inverse output","wrong interval counterexample")
    else:raise ValueError("accepted overlapping output")
    out["overlapping_output"]={"failed_claim":"satisfiable inverse write inside digest descriptor"}
    return out


def verify(args,work):
    from triton import __file__ as triton_file
    import capstone
    root=args.source.resolve()
    sys.path[:0]=[str(root/"proof"/n) for n in ("client-p384-signature-input","client-p384-field-add",
                                                 "client-cose-signature","nsm-issuer","client-p384")]
    from frames import schedule,context,caller,frames_written,zero_table,cleanse_table
    from native_trace import fixtures
    from dispatch import N,integration
    data=args.elf.read_bytes()
    require(sha(data)==CLIENT,"different trusted client")
    evidence={}
    for name,digest in PARENTS.items():
        raw=(root/name).read_bytes()
        require(sha(raw)==digest,"parent "+name)
        evidence[name]=json.loads(raw)
    sig=evidence["proof/client-p384-signature-input/evidence.json"]
    pool=evidence["proof/client-p384-context-pool/evidence.json"]
    growth=evidence["proof/client-p384-blind-growth/evidence.json"]
    inverse=evidence["proof/client-p384-inverse/evidence.json"]
    require(inverse["inverse_method_slot"]==400 and inverse["method_value"]==0,"default group inverse method")
    require(pool["callback"]["scratch_offsets"]==[0,24,48,72] and pool["callback"]["allocation_bytes"]==[72,128,400]
            and sig["caller_cuts"]["digest_entry"]=="0x3cbbe4" and sig["allocation"]["maximum_requested_payload_bytes"]==192,
            "initial pool and exact import composition")
    pinned=sig["tool_sha256"]
    for key in ("clang","lld","qemu"):
        require(sha(getattr(args,key).read_bytes())==pinned[key],"different "+key)
    require(sha(Path(capstone._cs._name).read_bytes())==pinned["capstone"],"Capstone")
    require(sha(Path(triton_file).read_bytes())==pinned["triton"],"Triton")
    for file in Path(triton_file).with_name("triton_library.libs").iterdir():
        if file.is_file():require(sha(file.read_bytes())==pinned[file.name],"solver library")
    require(sha(args.solver.read_bytes())==growth["solver_sha256"],"integer solver")
    routes, inputs=routes_from_source(root,args)
    short=schedule(routes,1)
    require(all(schedule(routes,w)==short for w in range(2,6)),"all five short widths")
    full=schedule(routes,6)
    paths={"short_scalar":context(data,short),"six_word_scalar":context(data,full)}
    require(paths["short_scalar"]["slots"]==[4,5,5] and paths["six_word_scalar"]["slots"]==[4,5],"actual borrowed pool slots")
    # For any caller prefix of one to fourteen records there is room for all
    # these nested borrows in a single sixteen-record block.
    generic={}
    for p in range(1,15):
        for name,events in (("short",short),("six",full)):
            if p==4:
                r=paths["short_scalar" if name=="short" else "six_word_scalar"]
            else:
                r=context(data,events,prefix=p)
            require(r["slots"]==([p,p+1,p+1] if name=="short" else [p,p+1]),"arbitrary occupied prefix")
            generic[f"{p}/{name}"]=r["symbolic_claims"]
    cut={f"{f}/{ok}":caller(data,N,f,ok) for f in (0,4) for ok in (False,True)}
    ranges=frames_written(args.solver)
    clear={"cleanse":cleanse_table(data),"memset_ZVA":zero_table(data,True),"memset_vector":zero_table(data,False)}
    sys.path.insert(0,str(root/"proof/client-p384-blind-growth"))
    import services
    symbols,_=integration.native.elf.machine.symbols(data)
    linked={r["symbol"]:r["address"] for r in symbols}
    growing={"empty":services.check_expand(data,linked,0,False,False)}
    for top in range(12):
        growing[str(top)]=services.check_expand(data,linked,top,True,False)
    neg=controls(data,short,N,args.solver)
    native=fixtures(args,root,HERE,work,routes,CLIENT)
    require(native["profiles"]["max"]==native["profiles"]["cortex-a53"],"native profiles differ")
    for name in ("check.py","routes.py","frames.py","native_trace.py","public.c","README.md"):
        inputs[str(LEAF/name)]=sha((HERE/name).read_bytes())
    for name in ("proof/client-p384/fixture.S","proof/client-p384/vectors.py","experiments/arm64-client/profiles.json",
                 "tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[name]=sha((root/name).read_bytes())
    for mod in tuple(sys.modules.values()):
        file=getattr(mod,"__file__",None)
        if file and file.endswith(".py"):
            path=Path(file).resolve()
            if path.is_relative_to(root):inputs[path.relative_to(root).as_posix()]=sha(path.read_bytes())
    return dict(schema=1,scope="Successful ordinary group-order inversion between four ECDSA scratch borrows and digest import",
                client_sha256=CLIENT,inputs_sha256=inputs,parents_sha256=PARENTS,tool_sha256=dict(pinned,z3_executable=growth["solver_sha256"],llvm19=LLVM),
                pool=dict(digest_slot=2,digest_byte_range=[48,72],inverse_output_slot=1,
                          initial_use=4,returned_use=4,initial_depth=1,returned_depth=1,
                          routes_by_scalar_top={"1..5":paths["short_scalar"],"6":paths["six_word_scalar"]},
                          reusable_prefix_claims=generic),
                caller_cuts=cut,extracted_routes=routes,owned_write_regions=ranges,private_table=clear,
                ordinary_growth_claims=growing,semantic_controls=neg,native_fixture=native,
                import_bound=dict(maximum_malloc_calls=5,maximum_requested_payload_bytes=192,
                                  requires_default_allocation_and_owned_operand_frames=True),
                remaining_conditions=["selected default group and valid normalized nonzero scalar below its order",
                                      "successful ordinary inverse with previously proved numerical leaf write frames on the linked operand layouts",
                                      "live aligned disjoint pool, frame indexes, stack, old and new limb allocations; valid moves and documented memcpy/free/allocator framing"])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path);p.add_argument("--source",type=Path,default=ROOT)
    for key in ("solver","clang","lld","qemu"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--tmpdir",type=Path);p.add_argument("--check",type=Path);p.add_argument("--output",type=Path)
    args=p.parse_args()
    args.elf=args.elf.resolve()
    for key in ("solver","clang","lld","qemu"):setattr(args,key,getattr(args,key).absolute())
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as tmp:
        body=json.dumps(verify(args,Path(tmp)),indent=2,sort_keys=True)+"\n"
    if args.check:require(args.check.read_text()==body,"receipt differs")
    if args.output:args.output.write_text(body)
    elif not args.check:print(body,end="")

if __name__=="__main__":main()
