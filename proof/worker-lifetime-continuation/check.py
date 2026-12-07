#!/usr/bin/env python3
"""Static, ordinary ARM64 worker lifetime across provider drop, error construction and reset."""
import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PARENTS = {
    "proof/decoder-return-lifetime/evidence.json": "5e4f89ae198a8ddcd569101a7a05607f6832855e6886572728f07623936143eb",
    "proof/model-decoder/service_transport_handoff_evidence.json": "1294ac78ee54c970d1b2076e3835106ddbd68d521a3d8b45b0ef58e6f9ada933",
    "proof/retired-decoder-response-write/evidence.json": "048d6cd2c4d834b075fe3d6f915eba290e6805d1489e06d2b232e743d5bb8668",
    "proof/retired-decoder-boundary/evidence.json": "eee1a521bf78279fdcf3c146a0a7f7535cc5f79e64fc7fc245f08f9a2ca8e035",
}
SOURCE = ("check.py","allocator.py","continuation.py","bindings.py","owners.py","group_policy.py","allocation_inputs.py")


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def require(test,message):
    if not test:
        raise ValueError(message)


def preservation(z3, bound, lower, upper, known):
    end = min(-bound,upper)
    require(lower < end and end <= upper, "empty or inverted preserved interval")
    zeros=[k for k in known if lower<=k<end]
    # Arbitrary byte array, old W, and independently located writes. This rule
    # composes for ordinary finite execution, including loops and all recursive calls.
    code=f"""(set-logic ALL)
(declare-const w Int)(declare-const k Int)(declare-const a Int)
(declare-const m (Array Int (_ BitVec 8)))(declare-const v (_ BitVec 8))
(assert (and (<= (+ w {lower}) k) (< k (+ w {end}))))
(push)(assert (>= a (- w {bound})))(check-sat)
(assert (distinct (select (store m a v) k) (select m k)))(check-sat)(pop)
(push)(assert (or (< a (+ w {lower})) (>= a (+ w {upper}))))(check-sat)
(assert (distinct (select (store m a v) k) (select m k)))(check-sat)(pop)
"""
    result=subprocess.run([z3,"-in"],input=code,text=True,capture_output=True,check=True)
    require(result.stdout.split()==["sat","unsat","sat","unsat"] and not result.stderr,"byte preservation")
    return {"deepest_possible_worker_relative_write":-bound, "preserved_worker_relative_interval":[lower,end],
            "receipt_snapshot_bytes_preserved":end-lower, "previous_zero_bytes_preserved":len(zeros)}


def changed_image(image,pc,word):
    copy=bytearray(image)
    start=struct.unpack_from("<Q",image,32)[0]
    width,count=struct.unpack_from("<HH",image,54)
    for j in range(count):
        kind,flags,pos,va,_,n,_,_=struct.unpack_from("<IIQQQQQQ",image,start+j*width)
        if kind==1 and flags==5 and va<=pc<va+n:
            struct.pack_into("<I",copy,pos+pc-va,word)
            return bytes(copy)
    raise ValueError("missing control instruction")


def controls(image,parent,relro):
    import allocator
    import bindings
    import group_policy
    from machine import REGIONS, decode, part
    def wrong_count():
        pc, size = allocator.MORE["slot"]
        code = decode(part(image, pc, size), pc)
        code |= decode(bytes.fromhex("1f2003d5"), 0xB87D58)
        starts = {p:n for n,(p,_) in (REGIONS | allocator.MORE).items()}
        group_policy.choices(image, code, starts, parent["allocator_rank"]["physical_stride_units"])
    def reject(name,fn,diagnostic):
        try:
            fn()
        except ValueError as exc:
            require(diagnostic in str(exc),name+" failed at wrong obligation: "+str(exc))
            return name
        raise ValueError("unexpected passing control "+name)
    def bad_table(img,p,z,flags,**kwargs):
        raw=relro(img,p,z,flags,**kwargs)
        return struct.pack("<Q",0xB417DC)+raw[8:] if p==0xBAE3E8 else raw
    return [
        reject("different_DH_drop_table",lambda:bindings.bind(image,bad_table),"different resolved destructor"),
        reject("lost_constructor_member",lambda:bindings.copy_constructor(
            changed_image(image,0xB057FC,0xD503201F)),"constructor changed provider bytes"),
        reject("different_cleanup_object",lambda:bindings.bind(
            changed_image(image,0xB05DA4,0x910003E0),relro),"native cleanup binding at 0xb05da4"),
        reject("lost_runtime_logger_guard",lambda:bindings.bind(
            changed_image(image,0xB142BC,0xD503201F),relro),"native cleanup binding at 0xb142a4"),
        reject("different_slow_root_class",lambda:allocator.analyze(image,parent,override=[
            ("malloc",0xB88678,0x2A1F03E0)]),"requested root class"),
        reject("recursive_slot_frame_restore_lost",lambda:allocator.analyze(image,parent,override=[
            ("slot",0xB87C90,0xD503201F)]),"restore"),
        reject("changed_compiled_group_count", wrong_count, "large allocation group policy"),
        reject("missing_allocator_initialization_guard",lambda:allocator.analyze(image,parent,override=[
            ("meta",0xB87768,0xD503201F)]),"allocator-ready guard"),
    ]


def run(root,role,path,parents,z3,work):
    import allocator
    import bindings
    import continuation
    import owners
    import check_service_transport_handoff as handoff
    from machine import part

    image=path.read_bytes()
    h=sha(image)
    lifetime, traffic, before, seal=parents
    previous=lifetime["images"][role]
    start=before["images"][role]
    require(h==previous["elf_sha256"]==traffic["profiles"][role]["elf_sha256"]==start["elf_sha256"],
            "different selected worker")
    lower,upper=start["retired_interval_worker_sp"]
    require([lower,upper]==[-8840,-672] and start["zero_bytes_preserved"]==88
            and previous["preserved_reset_entry_bytes"]==8168 and
            previous["retired_session_sp_interval"]==[lower-0x880,upper-0x880], "wrong snapshot join")
    require(previous["arms"]["zero_status"]["first"]=="0xb0d380" and
            previous["arms"]["nonzero_status"]["first"]=="0xb0d390","different reset boundary")
    relro=handoff.integration.native.elf._linked_data
    owner=owners.branch_owners(root,path,role,work,part)
    abi=bindings.bind(image,relro)
    allocator.checked_cuts(image,previous)
    import group_policy
    import machine
    tab = tuple(previous["allocator_rank"]["physical_stride_units"])
    slot_pc, slot_size = allocator.MORE["slot"]
    starts = {p:n for n,(p,_) in (machine.REGIONS | allocator.MORE).items()}
    counts = group_policy.choices(image, machine.decode(part(image,slot_pc,slot_size),slot_pc), starts, tab)
    malloc,alloc_regions=allocator.analyze(image,previous,counts=counts)
    fast_malloc,_=allocator.analyze(image,previous,no_new_group=True,counts=counts)
    routines,depth=continuation.analyze(image,previous,malloc)
    _,fast=continuation.analyze(image,previous,fast_malloc)
    first = seal["images"][role]
    require(first["elf_sha256"] == h and before["parents_sha256"]["proof/retired-decoder-boundary/evidence.json"]
            == PARENTS["proof/retired-decoder-boundary/evidence.json"], "different earlier zero certificate")
    displacement = first["response_write_entry"]["serve_frame_bytes"]
    spans = first["response_seal"]["poly_wrapper_zero"]
    scatter = first["response_seal"]["snow_strided_zero"]
    known = {i-displacement for lo,hi in spans for i in range(lo,hi)}
    known |= {scatter["first"]-displacement+scatter["step"]*j for j in range(scatter["count"])}
    require(known == (set(range(-1040,-984)) | {-800+4*j for j in range(32)}),
            "different concrete zero locations")
    require(len(known)==start["zero_bytes_preserved"],"different zero footprint")
    rows={}
    for page,data in depth.items():
        row={case:preservation(z3,bound,lower,upper,known) for case,bound in data.items()}
        row["existing_small_slots"]=preservation(z3,fast[page]["frame_error"],lower,upper,known)
        require(row["match"]["receipt_snapshot_bytes_preserved"]==8168 and
                row["existing_small_slots"]["receipt_snapshot_bytes_preserved"]==8168,
                "lost complete ordinary snapshot")
        rows[page]=row
    return {"service_sha256":h, "ownership":owner,"provider_and_error_abi":abi,
            "earlier_zero_geometry":{"interval":[-1040,-984],"first":-800,"stride":4,"count":32},
            "pages":rows, "new_zero_bytes_credited":0,"native_counts_per_physical_class":counts,"malloc_bytes_below_its_entry_sp":malloc,
            "allocator_graph":alloc_regions,"continuation_graph":routines,
            "instruction_sha256":{n:sha(part(image,p,z)) for n,(p,z) in
                                  (continuation.RANGES | allocator.MORE).items()},
            "negatives":controls(image,previous,relro)}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("original",type=Path)
    p.add_argument("framed",type=Path)
    p.add_argument("--source-root",type=Path,default=HERE.parents[1])
    p.add_argument("--z3",default="z3")
    p.add_argument("--write",action="store_true")
    a=p.parse_args()
    root=a.source_root.resolve()
    sys.path[:0]=[str(root/"proof/decoder-return-lifetime"),str(root/"proof/model-decoder")]
    parents=[]
    for name,pin in PARENTS.items():
        raw=(root/name).read_bytes()
        require(sha(raw)==pin,"changed parent "+name)
        parents.append(json.loads(raw))
    for n,pin in parents[0]["article_sha256"].items():
        require(sha((root/"proof/decoder-return-lifetime"/n).read_bytes())==pin,"changed parent article "+n)
    for n,pin in parents[1]["source_inputs_sha256"].items():
        require(sha((root/n).read_bytes())==pin,"changed parent source "+n)
    import capstone
    version=subprocess.check_output([a.z3,"--version"],text=True).strip()
    tools={"capstone":capstone.__version__,"triton":importlib.metadata.version("triton-library"),"z3":version}
    require(tools==parents[0]["tools"],"different verified toolchain")
    result={"schema":1,"tools":tools,"parents_sha256":PARENTS,"article_sha256":
            {n:sha((HERE/n).read_bytes()) for n in SOURCE},"profiles":{},
            "scope":{"stable_zero_log_filter":True,"no_active_aio":True,"normally_returning_close":True,
                     "no_pending_cancellation_on_checked_path":True,"initialized_valid_mallocng_arena":True,
                     "stable_allocator_page_size":True,"successful_error_allocations":True,
                     "requires_allocator_kernel_separation":True,"horizon":"before_connected_close",
                     "reached_response_and_decision":True,"physical_erasure":False,
                     "covers_unwind_or_process_disposal":False}}
    for role,path in (("original",a.original),("framed",a.framed)):
        with tempfile.TemporaryDirectory() as folder:
            result["profiles"][role]=run(root,role,path,parents,a.z3,Path(folder))
    data=json.dumps(result,sort_keys=True,indent=2)+"\n"
    dest=HERE/"evidence.json"
    if a.write: dest.write_text(data)
    else: require(dest.read_text()==data,"canonical receipt differs")
    print("Both workers preserve the complete receipt-decision snapshot on ordinary success through connected-close entry.")


if __name__=="__main__":
    main()
