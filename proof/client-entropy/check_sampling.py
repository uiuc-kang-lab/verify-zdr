#!/usr/bin/env python3
"""Check both machine return relations and their finite challenge/ephemeral sampling law."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_rng import CLIENT, HERE, ROOT, integration, solver_check, verify as verify_provider
from transition import bv, loop_vcs

BOUNDARY = ROOT / "tee/boundary/src"
PROOF = HERE / "sampling.rs"


def body(source, function):
    pattern = rf"pub open spec fn {function}\([^{{}}]*\)->bool\s*\{{([^{{}}]+)\}}"
    found = re.findall(pattern, source)
    if len(found) != 1:
        raise ValueError(f"expected one flat predicate {function}")
    return " ".join(found[0].split())


def machine_predicates(source):
    """Lower the two actual Verus predicates, rejecting unsupported syntax.

    ret is signed i64, errno signed i32, need positive and <= isize::MAX.
    Under a nonnegative lower bound, an unsigned comparison to need agrees
    with the Verus mathematical comparison on the positive branch.
    """
    retry = re.fullmatch(r"c\.returned == (-?\d+) && c\.errno == (-?\d+)", body(source, "interrupted"))
    advance = re.fullmatch(r"(\d+) < c\.returned <= need", body(source, "progress"))
    if not retry or not advance:
        raise ValueError("unsupported Verus syntax in machine predicates")
    r, e = map(int, retry.groups())
    low = int(advance[1])
    if not (-2**63 <= r < 2**63 and -2**31 <= e < 2**31 and 0 <= low < 2**63):
        raise ValueError("return classifier literal out of range")
    return (f"(and (bvsgt ret {bv(low)}) (bvule ret need))",
            f"(and (= ret {bv(r)}) (= errno {bv(e,32)}))")


def kernel_inputs(directory):
    """Use the complete checked finite module and the original clamp definitions."""
    finite = (BOUNDARY / "challenge_sampling.rs").read_bytes()
    encoding = (BOUNDARY / "noise_encoding.rs").read_text()
    first, following = "pub open spec fn clamp_model(", "pub proof fn clamp_idempotent("
    if encoding.count(first) != 1 or encoding.count(following) != 1:
        raise ValueError("clamp source boundary changed")
    clamp = encoding[encoding.index(first):encoding.index(following)]
    if "pub proof fn raw_seed_roundtrip(" not in clamp or "pub proof fn clamped_seed_roundtrip(" not in clamp:
        raise ValueError("missing original raw or clamped inverse")
    (directory/"challenge_sampling.rs").write_bytes(finite)
    (directory/"noise_encoding.rs").write_text("use vstd::prelude::*;\nverus! {\n"+clamp+"\n}\n")
    (directory/"lib.rs").write_text("mod challenge_sampling; mod noise_encoding; mod sampling;\n")


def run_verus(verus, root, proof, mutant=False):
    (root/"sampling.rs").write_text(proof)
    cmd = [str(verus),"--num-threads","1","--no-cheating","--triggers-mode","silent",
           "--crate-type","lib","--crate-name","client_entropy_sampling"]
    result = subprocess.run(cmd + [str(root/"lib.rs")], text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=360)
    summary = re.search(r"verification results:: (\d+) verified, (\d+) errors?", result.stdout)
    if not summary or re.search(r"error\[E\d+\]|resource limit|rlimit|timed out", result.stdout, re.I):
        raise RuntimeError(result.stdout)
    verified, errors = map(int,summary.groups())
    if mutant:
        if not result.returncode or not errors or not any(
                diagnosis in result.stdout for diagnosis in (
                    "postcondition not satisfied", "precondition not satisfied", "assertion failed")
        ):
            raise RuntimeError("Expected semantic Verus rejection\n" + result.stdout)
    elif result.returncode or errors or not verified:
        raise RuntimeError(result.stdout)
    return verified, errors


def replace_one(source, old, new):
    if source.count(old) != 1:
        raise ValueError("ambiguous or missing mutation anchor")
    return source.replace(old,new,1)


CONTROLS = {
    "retry-consumes-a-byte": ("fill(need,log.skip(1),raw)}","fill(need,log.skip(1),raw.skip(1))}"),
    "reuse-earlier-tape-byte": ("log.skip(1),raw.skip(n)) {","log.skip(1),raw.skip(n-1)) {"),
    "ignore-revealed-challenge": ("fill(32,next(h,c),left)", "fill(32,next(h,Seq::empty()),left)"),
    "replace-private-output-with-challenge": ("Some((c,ephemeral,rest)), None=>None,",
                                             "Some((c,c,rest)), None=>None,"),
    "reuse-the-first-collision-index": ("fill(32, log_j, finite::bytes(tape[j],32) + tail_j)",
                                       "fill(32, log_j, finite::bytes(tape[i],32) + tail_j)"),
    "clamp-public-draw": ("encoding::clamp_model(e)==scalar &&", "encoding::clamp_model(c)==scalar &&"),
    "discard-one-fiber-bit": ("c+encoding::restore(encoding::clamp_model(e),encoding::removed_bits(e))",
                              "c+encoding::restore(encoding::clamp_model(e),encoding::removed_bits(e)&15u8)"),
}


def verify(elf, verus, controls):
    source=PROOF.read_text()
    solver=verus.parent/"z3"
    provider=verify_provider(elf, solver)
    layout=json.loads((HERE/"layout.json").read_text())
    with tempfile.TemporaryDirectory() as folder:
        work=Path(folder)
        integration.bind_code(elf,work,CLIENT,layout)
        images={k:(int(layout[k]["pc"],16),(work/(k+".bin")).read_bytes()) for k in ("osrng","file_fill")}
        rules=machine_predicates(source)
        for name,img in images.items():
            solver_check(solver,loop_vcs(img,name=="file_fill",*rules))
        kernel_inputs(work)
        good, _=run_verus(verus,work,source)
        result=dict(native_provider=provider, sampling_predicate_queries_unsat=len(images), verified=good,
                    verus_sha256=integration.native.sha(verus), solver_sha256=integration.native.sha(solver))
        if controls:
            rejected={}
            for name,(old,new) in CONTROLS.items():
                _, rejected[name]=run_verus(verus,work,replace_one(source,old,new),True)
            result["semantic_verus_rejections"]=rejected
            wrong={}
            for name,old,new in (("retry-EIO","c.errno == 4","c.errno == 5"),
                                 ("discard-one-byte-returns","0 < c.returned <= need","1 < c.returned <= need")):
                rules=machine_predicates(replace_one(source,old,new))
                for path,img in images.items():
                    try:
                        solver_check(solver,loop_vcs(img,path=="file_fill",*rules))
                    except ValueError as e:
                        if str(e)!="native transition admits a counterexample: sat":
                            raise
                    else:
                        raise ValueError("wrong sampling predicate passed the native loop")
                wrong[name]=len(images)
            result["native_classifier_counterexamples"]=wrong
        result["inputs"]={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest() for path in (
            PROOF,Path(__file__),HERE/"transition.py",HERE/"check_rng.py",HERE/"consumer.py",HERE/"layout.json",
            BOUNDARY/"challenge_sampling.rs",BOUNDARY/"noise_encoding.rs")}
        return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("--verus",type=Path,default=Path(os.environ.get("ZDR_VERUS",ROOT/".tools/verus/verus-x86-linux/verus")))
    p.add_argument("--controls",action="store_true")
    args=p.parse_args()
    print(json.dumps(verify(args.elf,args.verus.resolve(),args.controls),indent=2))
