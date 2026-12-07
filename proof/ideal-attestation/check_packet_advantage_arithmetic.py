#!/usr/bin/env python3
"""Replay the nonnegative polynomial and signed probability arithmetic for the application game."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile

from check_joint_game import BOUNDARY, HERE, ROOT, capture, sha, strict
from packet_advantage_arithmetic_vectors import vectors

ARTICLE = HERE / "packet_advantage_arithmetic.rs"
PARENT = HERE / "joint_header_callback_bound_evidence.json"
PIN = "fbbfcd8ce4df5b371377680c5bd93a07d8f860fdcb3235f7c93e77195aa539e8"
CONTROLS = (
    ("appended","discard_earlier_monomials",
     "eval(terms.drop_last(),counts,nums)+value(terms.last(),counts,nums)","value(terms.last(),counts,nums)"),
    ("factor_push","drop_resource_exponent",
     "product(powers.drop_last(),counts)*power(counts[j as int],k)","product(powers.drop_last(),counts)*counts[j as int]"),
    ("product_increases","permit_counts_above_cap",
     "#[trigger] self.counts[i]<=cap.counts[i]","#[trigger] self.counts[i]<=cap.counts[i]+1"),
    ("polynomial_bound","lose_rational_leaf_domination",
     "(#[trigger] self.nums[i])*cap.den<=cap.nums[i]*self.den","(#[trigger] self.nums[i])*cap.den<=cap.nums[i]*self.den+cap.den"),
    ("common_denominator","duplicate_leaf_denominator",
     "else if i==r.len()-1 {denominator(r.drop_last())}","else if i==r.len()-1 {denominator(r)}"),
    ("reciprocal","erase_positive_reciprocal",
     "requires positive(r),0<=i<r.len(),r[i].num==1,r[i].den==h","requires positive(r),0<=i<r.len(),r[i].num==0,r[i].den==h"),
    ("signed_bound","double_fair_challenge_allowance","wrong*den+2*w*num","wrong*den+4*w*num"),
    ("quantized","round_before_scaling_mass","let floor=(w*num)/den;","let floor=w*(num/den);"),
    ("quantized","round_allowance_up","let floor=(w*num)/den;","let floor=(w*num+den-1) as nat/den;"),
    ("quantized","discard_trivial_mass_cap","if floor<w {floor}else{w}","floor"),
    ("packet_budget","omit_complemented_driver_bound",
     "signed(guess(pass1,pass0,w),guess(pass0,pass1,w),w,reverse.numerator(terms),reverse.den),","true,"),
)


def prerequisites(v):
    if sha(PARENT) != PIN:
        raise ValueError("the application certificate changed")
    parent = json.loads(PARENT.read_bytes())
    for group in ("parents_sha256", "inputs_sha256"):
        for file, digest in parent[group].items():
            if sha(ROOT/file) != digest:
                raise ValueError(f"changed application input {file}")
    for name, digest in parent["tools_sha256"].items():
        if sha(v.parent/name) != digest:
            raise ValueError(f"changed tool {name}")
    return parent["tools_sha256"]


def boundary(w,v):
    return strict([v,"--crate-name","confined_boundary","--crate-type","lib","--no-cheating","--compile",
                   "--export",w/"boundary.vir","--out-dir",w,"--triggers-mode","silent","--num-threads","2",BOUNDARY],w)


def flags(w,v):
    return [v,"--crate-name","packet_advantage_arithmetic","--crate-type","lib","--import",f"confined_boundary={w}/boundary.vir",
            "--extern",f"confined_boundary={w}/libconfined_boundary.rlib","--no-cheating","--num-threads","1",
            "--rlimit","60","--triggers-mode","silent"]


def finish(w,v,bound):
    tools = prerequisites(v)
    args = flags(w,v)
    joined = strict([*args, ARTICLE],w)
    target = w/ARTICLE.name
    source = ARTICLE.read_text()
    diagnostic_flags = [arg for arg in args if arg != "--no-cheating"]
    rejected = {}
    for function,label,old,new in CONTROLS:
        if source.count(old) != 1:
            raise ValueError(label)
        target.write_text(source.replace(old,new))
        rc, log = capture([*diagnostic_flags,"--verify-only-module","packet_math","--verify-function","*"+function,target],w,ok=False)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)$",log,re.M)
        if (not rc or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or not re.search(re.escape(ARTICLE.name)+r":\d+:\d+",log)
                or re.search(r"error\[E|timeout|timed out|rlimit|resource limit|internal error",log,re.I)):
            raise ValueError(f"expected proof rejection of {label}\n"+log)
        rejected[label] = {"function":function,"diagnostic":error[1]}
    files = (Path(__file__).resolve(), ARTICLE, HERE/"packet_advantage_arithmetic_vectors.py",
             HERE/"joint_header_callback_bound.rs", ROOT/"tee/boundary/src/receipt_channel_hybrid.rs",
             HERE/"check_joint_game.py", ROOT/"proof/noise-packets/check_executable_observer.py",BOUNDARY)
    return {"strict_boundary":bound,"strict_packet_arithmetic":joined,"semantic_controls":rejected,
            "examples":vectors(),"parents_sha256":{str(PARENT.relative_to(ROOT)):PIN},"tools_sha256":tools,
            "inputs_sha256":{str(path.relative_to(ROOT)):sha(path) for path in files}}


def verify(w,v):
    prerequisites(v)
    return finish(w,v,boundary(w,v))


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    args=cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="packet-advantage-") as temp:
        result=verify(Path(temp),args.verus.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
