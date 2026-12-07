#!/usr/bin/env python3
"""Verify reached workspace and the conditional native no-partial-update path."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LEAF=Path("proof/client-p384-blinding-reserve")
ROOT=HERE.parents[1]
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
REV="984584d05b04b3012ecb52ed03c71751a395fee9"
PARENTS={
    "proof/client-p384-native-blinding/evidence.json":"9c7314c064a994fb770dbb5fb6260b7c72f1345b882aaff6e9f76c56d936159d",
    "proof/client-p384-blind-growth/evidence.json":"aa74ef4c1893559fa6ca093a82ada2b17320fca246a5d528457f097acf694af0",
    "proof/client-p384-blind-storage/evidence.json":"a2fda587a87c0d225223aa0d59402460882cdc93841e9cdc287023a3300f560d",
    "proof/client-p384-batch-affine/evidence.json":"201067ea5210f0f18f2d5aca2c07d5ad24ebe9eb0bfea10b0cdf80e616a6fa31",
    "proof/client-p384-mont-context/evidence.json":"1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5",
    "proof/p384-native-point-combination/evidence.json":"03532f0f970a57d8874d64e1c9f9df7b3cb19c8f5ac57452e1b3d8bda069ff40",
    "proof/client-p384-blind-caller/evidence.json":"db8b4abd1ab243273fd38bbfffb127f5a90b568935792f48a1b28211a1783d1c",
    "proof/client-p384-signature-input/evidence.json":"0e9163ccb4c4c55a6e8771cb1f2ba7b120f67184159596819bfb8207802ef70a",
    "proof/client-p384-context-pool/evidence.json":"0d6d4586db378f9237b0f2fb1e43115106d32cc91cdd98ee3b13324e6d05fffd",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok,why):
    if not ok:raise ValueError(why)


def child(part,args,change=None):
    cmd=[sys.executable,"-B",HERE/"flow.py",part,args.source,args.elf]
    if change:cmd.append(change)
    return subprocess.run(cmd,text=True,capture_output=True,timeout=180)


def controls(args,data,shapes):
    import budget
    from heap import allocate48,copy_occupied_limbs
    from execution import Slice
    from slots import same_slots
    seg=Slice(data,0x560b5c).segments
    def edit(pc,old,new):
        [off]=[o+pc-a for a,_,o,n,f in seg if f==5 and a<=pc<a+n]
        require(struct.unpack_from("<I",data,off)[0]==old,"source mutation word")
        r=bytearray(data);struct.pack_into("<I",r,off,new);return bytes(r)
    cases=(
        ("uncleared_allocation_bit",0x562124,0xb9001ac1,0xd503201f,
         lambda b:allocate48(b,7,False,False),"consume just the first"),
        ("return_previous_slot",0x5622fc,0x9b150880,0xaa0203e0,
         lambda b:allocate48(b,7,False,False),"read before initialization"),
        ("drop_last_live_limb",0x56c3a4,0xa93f34ac,0xd503201f,
         lambda b:copy_occupied_limbs(b,5),"copied occupied limbs"),
        ("erase_reborrowed_capacity",0x3a76f0,0xb900081f,0xb9000c1f,
         lambda b:same_slots(b,15),"retained limb capacity"))
    out={}
    for name,pc,old,new,fn,expected in cases:
        try:fn(edit(pc,old,new))
        except ValueError as e:require(str(e).startswith(expected),f"wrong counterexample for {name}: {e}")
        else:raise ValueError("accepted native substitution: "+name)
        out[name]=hex(pc)
    r=child("batch",args,"wrong_square_destination")
    require(r.returncode!=0 and "field result writes an unowned record" in r.stderr,"batch destination control")
    out["wrong_generator_square_destination"]="0x3d4bbc"
    for name in ("eleven_word_product","one_free_record","two_coordinates"):
        budget.verify(args.z3,shapes,name)
        out[name]="satisfiable counterexample to strengthened storage claim"
    return out


def verify(args,work):
    import capstone,triton
    root=args.source.resolve()
    sys.path[:0]=[str(root/"proof"/n) for n in ("client-p384-signature-input","client-p384-field-add",
                   "client-cose-signature","nsm-issuer","client-p384")]
    from slots import same_slots,canonical_unit_width
    from heap import allocate48,copy_occupied_limbs
    from execution import allocator
    from observations import archive
    from dispatch import integration
    import budget
    require(sha(args.elf)==CLIENT,"wrong approved software client")
    raw=args.elf.read_bytes()
    parents={}
    for path,h in PARENTS.items():
        require(sha(root/path)==h,"wrong parent "+path)
        e=json.loads((root/path).read_bytes())
        require(e["client_sha256"]==CLIENT,"parent client")
        parents[Path(path).parent.name]=e
    prior=parents["client-p384-native-blinding"]
    require(prior["wnaf"]["site"]=="0x3c9998" and prior["storage"]["post_draw_limb_bytes"]==424 and
            prior["wnaf"]["range_failure"]==dict(status=1,field_calls=0,same_coordinates_and_flag=True),
            "previous private draw or storage interface")
    pins=parents["client-p384-signature-input"]["tool_sha256"]
    tools={k:getattr(args,k) for k in ("clang","lld","qemu","z3")}
    tools.update(triton=Path(triton.__file__),capstone=Path(capstone._cs._name))
    tools.update({p.name:p for p in Path(triton.__file__).with_name("triton_library.libs").iterdir() if p.is_file()})
    for k,p in tools.items():require(sha(p)==pins[k],"different tool "+k)
    inputs={};cuts={}
    for part in ("generator","tables","batch","shapes"):
        r=child(part,args)
        require(r.returncode==0,part+" replay: "+r.stderr[-900:])
        doc=json.loads(r.stdout);inputs.update(doc["inputs"]);cuts[part]=doc["result"]
    require(all(cuts["tables"][k]==[row["generator_index"],row["table_points"]] for k,row in cuts["batch"].items())
            and len(cuts["tables"])==len(cuts["batch"])==16,"wrong generator slot/width")
    shape=cuts.pop("shapes")
    require(shape==parents["client-p384-blind-storage"]["checked_helper_shapes"],"native field resource interfaces")
    require(cuts["generator"]["Z_hex"]==hex((2**384)%int(prior["field_hex"],16))==
            hex(int(parents["client-p384-mont-context"]["group_fields"]["one_montgomery_hex"],16)),
            "different encoded field one")
    rows=parents["client-p384-batch-affine"]
    require(rows["caller"]["call"]=="0x3c9880" and "LINKED_BATCH_ALL_RECIPROCALS" in
            json.dumps(rows["hol"]) and "FINITE_ODD_TABLE_POINT" in parents["client-p384-blind-caller"]["hol"]["closed"],
            "different reciprocal or finite point theorem")
    width=canonical_unit_width(raw,int(prior["field_hex"],16))
    bounds=budget.verify(args.z3,shape)
    slots={str(i):same_slots(raw,i) for i in range(16)}
    heap={f"{i}/{int(old)}/{int(zero)}":allocate48(raw,i,old,zero) for i in range(32)
          for old in (False,True) for zero in (False,True)}
    calloc=[allocator(raw,48,flag,False,True) for flag in (False,True)]
    copies={str(i):copy_occupied_limbs(raw,i) for i in range(1,6)}
    entries={}
    syms,_=integration.native.elf.machine.symbols(raw)
    for name in ("ossl_ec_wNAF_mul","ossl_ec_GFp_simple_points_make_affine","ossl_ec_GFp_simple_blind_coordinates",
                 "BN_CTX_start","BN_CTX_get","BN_CTX_end","bn_wexpand","bn_expand2","CRYPTO_calloc",
                 "CRYPTO_zalloc","malloc","__libc_malloc_impl","__unlock","memcpy"):
        [rec]=[r for r in syms if r["symbol"]==name]
        pc,n=rec["address"],rec["size"]
        entries[name]=[hex(pc),n,hashlib.sha256(integration.native.elf._linked_data(raw,pc,n,5)).hexdigest()]
    neg=controls(args,raw,shape)
    native=archive(args,root,work,CLIENT)
    require(native["max"]==native["cortex-a53"],"CPU observation disagreement")
    for mod in tuple(sys.modules.values()):
        file=getattr(mod,"__file__",None)
        if file and file.endswith(".py"):
            p=Path(file).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=sha(p)
    for name in ("proof/client-p384/vectors.py","proof/client-p384/fixture.S","experiments/arm64-client/profiles.json",
                 "tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[name]=sha(root/name)
    for name in ("README.md","check.py","flow.py","slots.py","heap.py","budget.py","observations.py"):
        inputs[str(LEAF/name)]=sha(HERE/name)
    return dict(schema=1,client_sha256=CLIENT,source_revision=REV,parents_sha256=PARENTS,inputs_sha256=inputs,
                tools_sha256={k:pins[k] for k in tools},linked=entries,source_flow=cuts,normalized_reciprocal=width,retained_pool=slots,
                native_heap=dict(request_bytes=48,class_index=3,slot_stride=64,ordinary_non_singleton=True,
                    available_lowest_bit_index_cases=32,header_and_rotation_cases_per_index=4,paths=heap),
                ordinary_coordinate_growth=dict(calloc=calloc,copy_live_words=copies),
                storage=bounds,native=native,semantic_controls=neg,
                conditional_preservation=dict(all_six_finish=True,point_theorem="BLIND_LINKED_P384",
                    range_failure_preserves_original=True,no_independent_six_success_premise=True,
                    field_allocation_free_if_three_coordinate_capacities_at_least_six=True,
                    remaining_allocation_condition="at each needed coordinate growth: valid available ordinary musl class-3 slot",
                    outer_range_termination_required_for_a_return=True),
                premises=["successful preceding ordinary two-row batch of finite table points; canonical field and checked arithmetic contracts",
                          "exclusive valid context, balanced framed helpers, positive baseline pool use <= 2^32-5, frame depth <= 2^30-4",
                          "valid nonwrapping stack, separated owned coordinate and scratch storage; default normal allocation and framed releases",
                          "per needed 48-byte malloc: single-thread path with zero allocator lock, active non-singleton class-3 group, valid available slot and intact sentinel"],
                proves_unconditional_heap_availability=False,proves_operator_release=False)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=Path,default=ROOT)
    for n in ("elf","z3","clang","lld","qemu","work"):p.add_argument("--"+n,type=Path,required=True)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    with tempfile.TemporaryDirectory(dir=args.work) as d:doc=verify(args,Path(d))
    text=json.dumps(doc,indent=2,sort_keys=True)+"\n"
    if args.check:
        require(text==(HERE/"evidence.json").read_text(),"different reserve receipt")
        print("Verified the reached P-384 blinding workspace and conditional completion.")
    else:print(text,end="")

if __name__=="__main__":main()
