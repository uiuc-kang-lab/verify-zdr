#!/usr/bin/env python3
"""Replay P-384 Jacobian addition for the selected client."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys
import tempfile
import sympy

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE.parent/"client-p384"),str(HERE.parent/"client-p384-order")]
from dispatch import CLIENT, GROUP_METHOD, P, REV, selected, integration, relro, static_bindings
from native_add import EXEC, LEAVES, SLOTS, cases, run
from width import Counterexample
PARENTS={"proof/client-p384-point-mul/evidence.json":"70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e",
         "proof/client-p384-affine/evidence.json":"4ba386e34a3eb2fee7a154aad486102cf45400ca75d3a0f5b41792d154a977f7"}
HARNESS=("__libc_start_main","memset","EC_GROUP_new_by_curve_name","EC_POINT_new","BN_CTX_new","BN_new","BN_bin2bn",
         "BN_bn2binpad","EC_POINT_add","EC_POINT_is_at_infinity","ossl_ec_GFp_mont_field_decode","EC_POINT_set_to_infinity","EC_POINT_set_Jprojective_coordinates_GFp",
         "EC_POINT_get_affine_coordinates","EC_POINT_is_on_curve","read","write")


def sha(data):return hashlib.sha256(data).hexdigest()


def image(elf):
    data,_,base=selected(elf);static_bindings(data,base)
    for name,want in PARENTS.items():
        if sha((ROOT/name).read_bytes())!=want:raise ValueError("changed predecessor "+name)
    syms=integration.native.elf._symbol_locations(data)
    sym={}
    for name in sorted(set(EXEC+LEAVES+HARNESS)):
        [s]=[s for s in syms if s["symbol"]==name]
        pc=s["address"];sym[name]=(pc,integration.native.elf._linked_data(data,pc,s["size"],5))
    table=relro(data,GROUP_METHOD,416)
    for off,name in SLOTS.items():
        if struct.unpack_from("<Q",table,off)[0]!=sym[name][0]:raise ValueError("different addition method slot")
    parent=json.loads((ROOT/next(iter(PARENTS))).read_bytes())
    for name in ("ossl_ec_GFp_simple_add","EC_POINT_add","EC_POINT_dbl","ossl_ec_GFp_simple_dbl"):
        if sha(sym[name][1])!=parent["routine_sha256"][name]:raise ValueError("different point addition/doubling ABI")
    code={pc+i:b[i:i+4] for n in EXEC for pc,b in [sym[n]] for i in range(0,len(b),4)}
    return sym,code,table


def machine(elf):
    sym,code,table=image(elf);rows={}
    for case in cases():
        name=".".join(map(str,case))
        rows[name]=run(code,sym,table,GROUP_METHOD,case)
    return sym,rows


def controls(sym,code,table):
    changes=(
        ("copy_left_input_at_left_infinity",0x3d3860,"e1031aaa","e1031caa","left_infinity","wrong infinity copy"),
        ("test_d_instead_of_h",0x3d39e4,"e00f40f9","e0031baa","generic_odd","zero predicate selected wrong field difference"),
        ("store_x_in_y",0x3d3c2c,"a00a40f9","a00e40f9","generic_odd","wrong numerator for halving"),
        ("skip_odd_correction",0x3d3cf8,"e232ff97","1f2003d5","generic_odd","integer halving before correction"),
        ("omit_infinity_flag",0x3d3b6c,"bf2a00b9","1f2003d5","opposite","infinity flag"),
        ("double_old_destination",0x3d3a0c,"e2031caa","e20315aa","equal","helper ABI"))
    rejected={}
    for tag,pc,old,new,case,reason in changes:
        if code[pc].hex()!=old:raise ValueError("unexpected control site "+tag)
        try:run({**code,pc:bytes.fromhex(new)},sym,table,GROUP_METHOD,(case,False,False,"separate"))
        except Counterexample as exc:
            if str(exc)!=reason:raise ValueError("unexpected counterexample for "+tag) from exc
            rejected[tag]={"pc":hex(pc),"reason":reason}
        else:raise ValueError("undetected control "+tag)
    return rejected


def evidence(args):
    from algebra import kernel, SHARED
    from public_add import run as vectors
    import triton
    sym,code,table=image(args.elf)
    rows={".".join(map(str,case)):run(code,sym,table,GROUP_METHOD,case) for case in cases()}
    proofs=kernel(args,rows)
    for row in rows.values():row.pop("program",None)
    sources=[*sorted(HERE.glob("*.py")),HERE/"group.ml",HERE/"public.c",SHARED,
             HERE.parent/"client-p384/dispatch.py",HERE.parent/"client-p384/fixture.S",
             HERE.parent/"client-p384-order/width.py",HERE.parent/"client-p384-order/binding.py",
             ROOT/"experiments/static-sha256/check_primitive_vectors.py"]
    return {"schema":1,"source_revision":REV,"client_sha256":CLIENT,"parents_sha256":PARENTS,
            "public_entry":hex(sym["EC_POINT_add"][0]),"selected_add":hex(sym["ossl_ec_GFp_simple_add"][0]),
            "public_double_entry":hex(sym["EC_POINT_dbl"][0]),"selected_double":hex(sym["ossl_ec_GFp_simple_dbl"][0]),
            "group_method":hex(GROUP_METHOD),"method_slots":{str(k):v for k,v in SLOTS.items()},
            "field_prime":hex(P),"paths":rows,"success_cases":len(rows),
            "native_instruction_steps":sum(row["instructions"] for row in rows.values()),
            "semantic_controls":controls(sym,code,table),"field_theorems":proofs,
            "public_vectors":vectors(args.elf,sym,args.clang,args.lld,args.qemu,HARNESS),
            "triton_sha256":sha(Path(triton.__file__).read_bytes()),"sympy_version":sympy.__version__,
            "routine_sha256":{n:sha(sym[n][1]) for n in sorted((*EXEC,*LEAVES))},
            "sources_sha256":{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in sources}}


if __name__=="__main__":
    import os
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("--hol",type=Path,default=os.environ.get("HOLLIGHT_DIR"),required="HOLLIGHT_DIR" not in os.environ)
    p.add_argument("--hol-fifo",type=Path)
    p.add_argument("--hol-include",type=Path,action="append",default=[])
    p.add_argument("--hol-shared",type=Path)
    p.add_argument("--clang",default="clang")
    p.add_argument("--lld",default="ld.lld")
    p.add_argument("--qemu",default="qemu-aarch64")
    p.add_argument("--check",action="store_true",help="compare full computed receipt with the archived evidence")
    args=p.parse_args()
    payload=json.dumps(evidence(args),indent=2,sort_keys=True)+"\n"
    if args.check:
        if payload!=(HERE/"evidence.json").read_text():raise ValueError("different addition receipt")
        print("P-384 point addition evidence matched")
    else:sys.stdout.write(payload)
