#!/usr/bin/env python3
"""Replay general 0–12-limb P-384 order reduction on the selected ARM64 executable."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys

import kernel
import driver
from kernel import HERE,N,B,MASK
from proof import CLIENT,linked
from native_wide import run as vectors

ROOT=HERE.parents[1]
NARROW="proof/client-p384-remainder/evidence.json"
PRODUCTS="proof/client-p384-products/evidence.json"
PINS={NARROW:"8d860770380acaae403a68550b21ce8e8ca3bada400b17743ece44a878f3f4f5",
      PRODUCTS:"00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9"}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def pinned(p,want):
    if sha(p)!=want:raise ValueError(f"changed proof dependency: {p}")


def controls(s,code,entries):
    kernel.math_digit(s,wrong=True)
    kernel.recurrence(s,12,wrong=True)
    # A counterexample must satisfy the ordinary, valid instruction path.
    bad=[("lose-high-half-of-word-quotient","half_lo",0x3a1094,("orr","x0, x8, x15"),("mov","x0, x8"),
          (1,(2<<32)+5,0)),
         ("unsaturated-maximum-leading-word","estimate",0x3a362c,("mov","x20, #-1"),("mov","x20, #-2"),
          (MASK,0,0)),
         ("discard-high-halfword-remainder","half_hi",0x3a0ff8,("extr","x10, x10, x13, #0x20"),
          ("lsr","x10, x13, #0x20"),(1<<32,0,0))]
    for name,stage,pc,original,changed,seed in bad:
        if code[pc]!=original:raise ValueError(f"{name}: linked code mismatch")
        altered=code.copy();altered[pc]=changed
        m,pre,goal=kernel.estimate_path(altered,seed,stage)
        kernel.solve(s,"QF_BV",[*kernel.path_declarations(),*m.defs,f"(assert {pre})",
                                 "(assert "+kernel.ands(m.guards)+")",f"(assert (not {goal}))"],"sat")
    driver.leaf(s,code,False,wrong=True)
    altered=code.copy()
    if altered[0x3a360c]!=("str","x20, [x22, #-8]!"):raise ValueError("unexpected quotient store")
    altered[0x3a360c]=("str","xzr, [x22, #-8]!")
    driver.schedule(s,altered,entries,0,wrong="corrupt-stored-digit")
    binding_controls={"stale-denominator-spill":"quotient estimate denominator spill differs from its descriptor",
                      "shifted-frame-pointer":"quotient estimate frame does not match its linked base"}
    for perturbation,expected in binding_controls.items():
        try:
            driver.schedule(s,code,entries,7,wrong=perturbation)
        except ValueError as error:
            if str(error)!=expected:raise
        else:
            raise ValueError("accepted an inconsistent second-window layout")
    return ["drop-borrow-correction","advance-by-wrong-radix",*(b[0] for b in bad),
            "invert-seven-limb-subtraction-borrow","erase-stored-quotient-digit",*binding_controls]


def replay(args):
    if not __debug__:raise ValueError("normal Python assertion checking is required")
    for name,want in PINS.items():pinned(ROOT/name,want)
    narrow,prod=[json.loads((ROOT/name).read_text()) for name in (NARROW,PRODUCTS)]
    if prod["parents_sha256"][NARROW]!=PINS[NARROW]:raise ValueError("unmatched correction proofs")
    for rel,h in {**narrow["inputs"],**prod["inputs_sha256"],**prod["parents_sha256"]}.items():pinned(ROOT/rel,h)
    if prod["client_sha256"]!=CLIENT or prod["solver_sha256"]!=narrow["solver_sha256"]:
        raise ValueError("different product client or solver")
    pinned(args.solver,narrow["solver_sha256"])
    import capstone
    pinned(capstone._cs._name,narrow["decoder_library_sha256"])
    entries,code=linked(args.elf)
    for name in ("BN_div","bn_div_fixed_top","bn_correct_top","bn_mul_words"):
        row=entries[name];record=[row["pc"],row["bytes"],row["sha256"]]
        if record!=prod["linked_symbols"][name] or record!=narrow["linked_symbol_bytes"][name]:
            raise ValueError("inconsistent linked BN_div subcut")
    if (prod["exact_product_limb_limit"]!=12 or
        prod["division_abi"]!=["null quotient","requested output","distinct normalized product","original order","same context"] or
        prod["callback_modular_product_calls"]!=["0x3cbc38","0x3cbc54"]):
        raise ValueError("product caller boundary changed")
    sys.path.append(str(HERE.parent/"client-p384-products"))
    from words import A,D,row,polynomial
    pc=int(entries["bn_mul_words"]["pc"],16)
    count=row(args.solver,code,pc,6,False)
    if count!=prod["leaf_instruction_addresses_per_width"]["bn_mul_words"][5]:
        raise ValueError("changed six-limb multiplication contract")
    polynomial(args.solver,6,False)
    driver.product_leaf_layout(code,A,D)
    s=args.solver
    kernel.udiv_lemma(s);kernel.rewrite_mul(s);kernel.half_join(s);kernel.math_digit(s);kernel.next_window_bound(s)
    kernel.callback_products(s)
    path_counts={name:kernel.paths(s,code,name) for name in ("half_hi","half_lo","estimate")}
    by_offset=[path_counts["estimate"],*(kernel.paths(s,code,"estimate",i) for i in range(1,7))]
    for add in (False,True):driver.leaf(s,code,add);driver.row_algebra(s,add)
    widths=[]
    for t in range(13):
        count=kernel.recurrence(s,t)
        if driver.schedule(s,code,entries,t)!=count:raise ValueError("native/mathematical window counts differ")
        widths.append(count)
    results={"schema":"fv-zdr/client-p384-wide-remainder/v1","parents_sha256":PINS,
        "source_revision":prod["source_revision"],"client_sha256":CLIENT,"solver_sha256":narrow["solver_sha256"],
        "decoder_library_sha256":narrow["decoder_library_sha256"],"decoder_version":capstone.__version__,
        "linked_symbols":{name:[v["pc"],v["bytes"],v["sha256"]] for name,v in entries.items()},
        "word_and_estimate_exhaustive_paths":path_counts,"estimate_paths_by_window_offset":by_offset,
        "verified_estimate_frame_and_spill_entries":sum(widths),"actual_add_and_sub_window_offsets":7,"input_limb_counts":list(range(13)),
        "quotient_window_counts":widths,"executed_and_proved_symbolic_window_transfers":sum(widths),
        "replayed_six_limb_word_product":True,"word_leaf_checks":{"add":6,"subtract":7},
        "source_modular_product_call_sites":prod["callback_modular_product_calls"],"callback_product_specialization_checks":2,"public_input_limit_exclusive":B**12,
        "division_abi":prod["division_abi"],"positive_return":"canonical nonnegative product modulo the selected group order"}
    if args.controls:results["semantic_controls"]=controls(s,code,entries)
    if args.vectors:
        tools={n:sha(Path(shutil.which(str(v)) or v)) for n,v in (("clang",args.clang),("lld",args.lld),("qemu",args.qemu))}
        if tools!=narrow["native_tool_sha256"]:raise ValueError("different original-vector toolchain")
        results["native_tool_sha256"]=tools
        results["native"]=vectors(args.elf,entries,args)
    files=[*HERE.glob("*.py"),HERE/"wide.c",HERE/"README.md"]
    results["inputs_sha256"]={str(p.relative_to(ROOT)):sha(p) for p in sorted(files)}
    return results


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path);p.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls",action="store_true");p.add_argument("--vectors",action="store_true")
    p.add_argument("--clang",default="clang");p.add_argument("--lld",default="ld.lld");p.add_argument("--qemu",default="qemu-aarch64")
    p.add_argument("--tmpdir",type=Path)
    print(json.dumps(replay(p.parse_args()),indent=2,sort_keys=True))
