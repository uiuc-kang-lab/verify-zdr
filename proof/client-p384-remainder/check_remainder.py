#!/usr/bin/env python3
"""Verify and replay the selected ARM64 P-384 x-coordinate reduction."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

from proof import CASES, CLIENT, HERE, N, P, callback, correct_top, euclidean, linked, partitions
from proof import conditional_flags, quotient_word, scratch_separation, success
from vectors_native import run as native_vectors

ROOT=HERE.parents[1]
PARENT=ROOT/"proof/client-p384/scalar-evidence.json"
PARENT_SHA="5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def controls(code,entries,solver):
    # Changes are confined to the checker’s decoded instruction map.
    table=[
        ("omit-word-quotient",0x3a1094,("orr","x0, x8, x15"),("mov","x0, x15"),"word",2),
        ("erase-nonzero-top",0x3a72b8,("str","w8, [x0, #8]"),("str","wzr, [x0, #8]"),"top",2),
        ("decrement-equal-estimate",0x3a3688,("b.ls","#0x3a36bc"),("b.lo","#0x3a36bc"),"estimate",8),
        ("drop-product-borrow",0x3a11d4,("cset","w8, lo"),("mov","w8, wzr"),"tail",8),
        ("use-single-bit-mask",0x3a3714,("neg","x8, x0"),("mov","x8, x0"),"tail",8),
        ("add-borrow-to-quotient",0x3a35dc,("sub","x20, x20, x0"),("add","x20, x20, x0"),"tail",8),
        ("subtract-final-carry",0x3a35fc,("add","x8, x8, x0"),("sub","x8, x8, x0"),"tail",8),
        ("clear-remainder-high-limb",0x3adb34,("str","x9, [x8, x10, lsl #3]"),
         ("str","xzr, [x8, x10, lsl #3]"),"tail",6),
        ("alias-callback-destination",0x3cbcac,("mov","x0, x22"),("mov","x0, x1"),"callback",0),
    ]
    for name,pc,original,changed,stage,case in table:
        if code[pc]!=original:
            raise ValueError(f"{name}: unexpected instruction at {pc:#x}")
        mutated=code.copy()
        mutated[pc]=changed
        if stage=="word":
            quotient_word(solver,mutated,only=case)
        elif stage=="top":
            correct_top(solver,mutated,only=case)
        elif stage=="callback":
            try:
                callback(mutated,entries,0)
            except ValueError as exc:
                if str(exc)!="callback reduction uses different slots":
                    raise
            else:
                raise ValueError("callback alias change was accepted")
        else:
            success(solver,mutated,entries,*CASES[case],mutant=stage)
    conditional_flags(solver,code,wrong=True)
    return [r[0] for r in table]+["set-HI-on-false-CCMP-with-NZCV-zero"]


def checked(args):
    if not __debug__:
        raise ValueError("normal Python assertion checking is required")
    if sha(PARENT)!=PARENT_SHA:
        raise ValueError("parent scalar receipt changed")
    parent=json.loads(PARENT.read_text())
    if parent["client_sha256"]!=CLIENT or sha(args.solver)!=parent["solver_sha256"]:
        raise ValueError("solver or client differs from selected scalar proof")
    for rel,digest in parent["inputs"].items():
        if sha(ROOT/rel)!=digest:
            raise ValueError(f"changed parent dependency: {rel}")
    src=(ROOT/"tee/boundary/src/p384_signature.rs").read_text()
    for fn,value in (("field_prime",P),("group_order",N)):
        [decimal]=re.findall(r"pub open spec fn "+fn+r"\(\) -> int \{ (\d+)int \}",src)
        if int(decimal)!=value:
            raise ValueError(f"source {fn} differs from the linked order or prime")
    entries,code=linked(args.elf)
    import capstone
    decoder_lib=Path(capstone._cs._name)

    for cmp in range(-6,7):
        callback(code,entries,cmp)
    conditional_flags(args.solver,code)
    partitions(args.solver)
    scratch_separation(args.solver,code)
    euclidean(args.solver)
    word_checks=quotient_word(args.solver,code)
    top_checks=correct_top(args.solver,code)
    touched=set()
    for separate in (True,False):
        for case in CASES:
            touched.update(success(args.solver,code,entries,*case,separate=separate))
    failure_checks={}
    # For small tops padding needs another expansion; top six already has seven words.
    for case,expands in ((1,5),(6,4)):
        failures=[*(("BN_CTX_get",i+1) for i in range(4)),("BN_copy",1),
                  *(("bn_wexpand",i+1) for i in range(expands))]
        for cut in failures:
            success(args.solver,code,entries,*CASES[case],failure=cut)
        failure_checks[str(case)]=[f"{name}-{index}" for name,index in failures]
    results={"schema":"fv-zdr/client-p384-remainder/v1","source_revision":parent["source_revision"],
             "client_sha256":CLIENT,"parent_scalar_evidence_sha256":PARENT_SHA,
             "solver_sha256":sha(args.solver),"decoder":"Capstone 5.0.6 ARM64",
             "decoder_library_sha256":sha(decoder_lib),
             "callback_compare_results_checked":13,"finite_partition_checks":3,"scratch_separation_checks":1,
             "euclidean_integer_checks":1,"word_division_checks":word_checks,
             "ccmp_predicate_outcomes_checked":2,"narrow_classes_proving_ccmp_fallback_unreachable":word_checks,
             "normalization_checks":top_checks,
             "universal_success_queries":{"callback_distinct":2*len(CASES),"api_in_place":2*len(CASES)},
             "failure_checks_by_input_top":failure_checks,
             "distinct_instruction_addresses_in_main_positive_replay":len(touched),
             "linked_symbol_bytes":{k:[v["pc"],v["bytes"],v["sha256"]] for k,v in entries.items()}}
    if args.controls:
        results["semantic_controls"]=controls(code,entries,args.solver)
    if args.vectors:
        results["native"]=native_vectors(args.elf,entries,args.clang,args.lld,args.qemu,args.tmpdir)
        results["native_tool_sha256"]={name:sha(Path(shutil.which(tool) or tool))
                                       for name,tool in (("clang",args.clang),("lld",args.lld),("qemu",args.qemu))}

    inputs=[*HERE.glob("*.py"),HERE/"native.c",HERE/"README.md"]
    results["inputs"]={str(p.relative_to(ROOT)):sha(p) for p in sorted(inputs)}
    return results


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("elf",type=Path)
    ap.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    ap.add_argument("--controls",action="store_true")
    ap.add_argument("--vectors",action="store_true")
    ap.add_argument("--clang",default="clang")
    ap.add_argument("--lld",default="ld.lld")
    ap.add_argument("--qemu",default="qemu-aarch64")
    ap.add_argument("--tmpdir",type=Path)
    print(json.dumps(checked(ap.parse_args()),indent=2,sort_keys=True))
