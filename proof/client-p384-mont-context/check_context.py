#!/usr/bin/env python3
"""Check Montgomery contexts on the pinned ARM64 secp384r1 named-group paths."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess

import capstone
import triton

from binding_context import B,CURVE_B,CutMismatch,N,P,R,exercise,named,require
from linked_context import CLIENT,HERE,Image,expected
from vectors_context import native

ROOT=HERE.parents[1]
ORDER="proof/client-p384-order/evidence.json"
WIDE="proof/client-p384-wide-remainder/evidence.json"
MONT="proof/client-p384-mont-product/evidence.json"
PINS={ORDER:"155e81afa8796e3cc5410f3ca2d7dd6985ec4d0ba5eb7dce312ca79b80a67882",
      WIDE:"711d7983da6dcf6754ddf7a38df0455e07b290dc1d0bf2ca6a0f4d662cdf173e",
      MONT:"d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e"}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def pinned(path,want):
    require(sha(path)==want,f"changed proof dependency {path}")


def arithmetic(solver,m):
    e=expected(m);r=e["rr"];k=e["n0"];low=m%B
    inv=pow(B,-1,low)
    # Uniqueness of the remainder and of the quotient, and uniqueness of k:
    # low*k+1=B*t. Multiply a hypothetical equation by inv_low; subtract
    # the known one.  (low*inv_low-1)/B is an integer Bezout coefficient.
    inv_low=pow(low,-1,B);z=(low*inv_low-1)//B
    cases=[
        ["(declare-const q Int)","(declare-const s Int)",f"(assert (= {R**2} (+ (* {m} q) s)))",
         f"(assert (<= 0 s {m-1}))",f"(assert (or (distinct s {r}) (distinct q {R**2//m})))"],
        [f"(assert (not (and (= (+ 1 (* {low} {k})) (* {B} {inv})) (= (+ 1 (* {B} {z})) (* {inv_low} {low}))"
         f" (<= 0 {k} {B-1}) (= {384} (* 64 (div (+ {m.bit_length()} 63) 64))))))"],
        ["(declare-const w Int)","(declare-const h Int)",f"(assert (<= 0 w {B-1}))",
         f"(assert (= (+ (* {low} w) 1) (* {B} h)))",
         # Algebraic consequence of the previous equation and the checked Bezout identity.
         f"(define-fun t () Int (- (* {inv_low} (- h {inv})) (* {z} (- w {k}))))",
         f"(assert (distinct (- w {k}) (* {B} t)))"],
        ["(declare-const w Int)","(declare-const t Int)",f"(assert (<= 0 w {B-1}))",
         f"(assert (= (- w {k}) (* {B} t)))",f"(assert (distinct w {k}))"]]

    for lines in cases:
        inp="\n".join(["(set-logic QF_LIA)",*lines,"(check-sat)"])
        r=subprocess.run([solver,"-in"],input=inp,text=True,capture_output=True,timeout=25,check=True)
        require(r.stdout.strip()=="unsat" and not r.stderr,"arithmetic certificate failed")
    return len(cases)


def normalized(m):
    e=expected(m)
    return {"modulus_hex":format(m,"x"),"rr_hex":format(e["rr"],"x"),"rr_top":6,
            "natural_rr_limbs":(e["rr"].bit_length()+63)//64,"modulus_top":6,"n0_hex":format(e["n0"],"x"),
            "n0_high":0,"ri":384,"rr_sign":0,"modulus_sign":0}


def relro(image):
    data=image.data;start=struct.unpack_from("<Q",data,32)[0];stride,n=struct.unpack_from("<HH",data,54)
    spans=[]
    for i in range(n):
        kind,_,_,vaddr,_,filesz,_,_=struct.unpack_from("<II6Q",data,start+i*stride)
        if kind==0x6474e552:spans.append((vaddr,vaddr+filesz))
    require(spans,"missing ELF RELRO")
    return spans


def observations(s,spans):
    require(all(any(lo<=a and a+n<=hi for lo,hi in spans) for a,n in s.writable_reads),
            "arithmetic used a mutable process global")
    return {"public_calls_and_instructions":s.runs,"instructions":s.steps,"intermediate_checks":dict(s.cuts),
            "bn_ctx":dict(s.pool),"provider_calls":dict(s.helpers),"relro_reads_within_writable_segments":
            [[hex(a),n] for a,n in sorted(s.writable_reads)],"native_entries":dict(s.symbol_entries),
            "supplemental_instruction_counts":dict(s.aliases)}


def controls(image):
    table=[("drop-first-correction-word",0x3a89f8,"stp x8, xzr, [x20, #0x48]",None,N,"constructor fields"),
           ("set-single-radix-instead-of-square",0x3a8a08,"lsl w1, w8, #1",0x2a0803e1,P,"radix square operands"),
           ("omit-fixed-top-field-padding",0x3a8a60,"str w21, [x20, #8]",0xd503201f,P,"constructor fields"),
           ("omit-copied-correction-word",0x3a8ae0,"str x8, [x19, #0x48]",None,N,"copied fields"),
           ("omit-copied-radix-width",0x3a8ae8,"str w9, [x19, #0x58]",None,P,"copied fields")]
    for name,pc,original,changed,m,reason in table:
        raw=image.instruction(pc);op=next(image.decoder.disasm(raw,pc))
        require(op.mnemonic+" "+op.op_str==original,f"unexpected original instruction for {name}")
        if changed is None:changed=int.from_bytes(raw,"little")|31
        try:exercise(image,m,{pc:changed.to_bytes(4,"little")})
        except CutMismatch as error:
            require(str(error)==reason,f"{name} failed at an unrelated check")
        else:raise ValueError(f"accepted {name}")
    return [name for name,*_ in table]


def run(args):
    require(__debug__,"run without Python optimization")
    for path,v in PINS.items():pinned(ROOT/path,v)
    order,wide,mont=(json.loads((ROOT/path).read_text()) for path in (ORDER,WIDE,MONT))
    require({a["client_sha256"] for a in (order,wide,mont)}=={CLIENT},"different parent binaries")
    pinned(triton.__file__,order["triton_sha256"]);pinned(capstone._cs._name,wide["decoder_library_sha256"])
    pinned(shutil.which(str(args.solver)),wide["solver_sha256"])
    for name in ("clang","lld","qemu"):pinned(shutil.which(str(getattr(args,name))),mont["native_tool_sha256"][name])
    im=Image(args.elf);spans=relro(im)
    for name,parent in (("bn_mul_mont",mont),("bn_div_words",wide)):
        pc=im.entry(name);im.instruction(pc)
        require(im.text[im.names[pc]]==parent["linked_symbols"][name],"wrong summarized machine body")
    args.tmpdir=Path(args.tmpdir)
    runs={"named_and_copied":observations(named(im),spans),"field":observations(exercise(im,P),spans),
          "order":observations(exercise(im,N),spans)}
    ns=runs["named_and_copied"]["native_entries"]
    for name in ("EC_GROUP_new_by_curve_name","EC_POINT_is_on_curve","EC_GROUP_set_generator","EC_GROUP_dup",
                 "EC_KEY_set_group","ossl_ec_GFp_mont_group_set_curve","ec_precompute_mont_data"):
        require(ns.get(name,0)>0,f"missing named path {name}")
    require(ns["BN_MONT_CTX_set"]==2 and ns["BN_MONT_CTX_copy"]==4,"wrong number of context origins/copies")
    vectors=native(im,args)
    return {"schema":1,"client_sha256":CLIENT,"source_revision":mont["source_revision"],"parents_sha256":PINS,
            "contexts":{"field":normalized(P),"order":normalized(N)},"group_fields":{
                "field_context_offset":120,"order_context_offset":144,"one_montgomery_hex":format(R%P,"x"),
                "a_montgomery_hex":format((P-3)*R%P,"x"),"b_montgomery_hex":format(CURVE_B*R%P,"x"),
                "a_is_minus3":1,"precomputation_tag":0,"precomputation_pointer_is_null":True,"field_one_offset":128,"a_offset":96,"b_offset":104,"a_is_minus3_offset":112},
            "storage_model":{"heap":"fresh distinct aligned increasing addresses, successful valid requests",
                "scratch":"linked BN_CTX_new_ex/start/get/end/free with retained backing, repeated setup in same pool",
                "initial_globals":"pinned initialized RO and file-backed GNU_RELRO contents, no mutable data reads",
                "named_key_attachment":"fresh 104-byte zero storage with ordinary key method installed",
                "native_key_origin":"EC_KEY_new using real linked allocation and initialization",
                "relative_to_concrete_addresses":True,"unspecified_abi_inputs":"arbitrary GPRs, SIMD and NZCV; low D8..D15 and X19..X29 checked",
                "opaque_storage":["CRYPTO_malloc","CRYPTO_zalloc","CRYPTO_clear_free","CRYPTO_free","memset","memcpy","memmove"]},
            "linked_execution":runs,"arithmetic_unsat_checks":sum(arithmetic(args.solver,m) for m in (P,N)),
            "semantic_controls":controls(im),"native":vectors,"linked_symbols":dict(im.text),"solver_sha256":wide["solver_sha256"],
            "native_tool_sha256":mont["native_tool_sha256"],"decoder_library_sha256":wide["decoder_library_sha256"],
            "triton_sha256":order["triton_sha256"],"inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in
                [*sorted(HERE.glob("*.py")),HERE/"public.c",HERE/"README.md",HERE.parent/"client-p384/fixture.S",
                 HERE.parent/"client-p384/dispatch.py",HERE.parent/"client-p384-remainder/proof.py",
                 ROOT/"experiments/static-sha256/check_primitive_vectors.py"]}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf",type=Path);parser.add_argument("--solver",default="z3")
    parser.add_argument("--clang",default="clang");parser.add_argument("--lld",default="ld.lld")
    parser.add_argument("--qemu",default="qemu-aarch64");parser.add_argument("--tmpdir",default=None)
    args=parser.parse_args()
    import tempfile
    if args.tmpdir is None:args.tmpdir=tempfile.gettempdir()
    print(json.dumps(run(args),indent=2,sort_keys=True))
