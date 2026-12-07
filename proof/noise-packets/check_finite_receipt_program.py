#!/usr/bin/env python3
"""Qualify the finite program interpreter against public Noise and source replay."""

import argparse
import json
import os
from pathlib import Path
import re
import tempfile

import check_executable_observer as base

HERE = base.HERE
CODE = HERE / "finite_receipt_program.rs"
VECTORS = HERE / "finite_receipt_program_vectors.rs"
CONTROLS = {
    "release_on_instruction_budget_stop": ("guess",
        "if used>=op.poll_before {assert(schedule()(*p)(h) is None);assert(complete==h);return complement!=p.fallback;}",
        "if used>=op.poll_before {assert(schedule()(*p)(h) is None);assert(complete==h);return complement==p.fallback;}"),
    "ignore_direction_on_revisit": ("lookup", " && s[i].reverse==op.reverse", ""),
    "restart_relative_byte_at_zero": ("read", "byte_at(fields,w,w,start+op.offset)", "byte_at(fields,w,w,op.offset)"),
    "replace_initial_write_cut": ("guess", "Some(pair)=>pair,", "Some(pair)=>(pair.0,op.first_cut),"),
    "take_miss_on_match": ("guess", "if value==op.expected {op.yes} else {op.no}",
                           "if value==op.expected {op.no} else {op.yes}"),
    "advance_one_extra_byte": ("guess", "cursor:cursor+count,written", "cursor:cursor.saturating_add(count).saturating_add(1),written"),
    "overcount_short_receipt": ("available", "else {(n-4) as u128}", "else {n as u128}"),
    "change_missing_byte_result": ("read", "if op.offset>=n {None}", "if op.offset>=n {Some(0)}"),
    "reverse_exhausted_budget_result": ("guess", "Node::Read(_)=>complement!=p.fallback", "Node::Read(_)=>complement==p.fallback"),
}

def source(verus, rustc):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        positive = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent",
                    "--out-dir", work]
        boundary = base.strict([*positive, "--crate-name", "confined_boundary", "--no-cheating", "--compile",
                                "--export", work / "boundary.vir", base.ROOT / "tee/boundary/src/lib.rs"], work)
        imports = ["--import", f"confined_boundary={work}/boundary.vir", "--extern",
                   f"confined_boundary={work}/libconfined_boundary.rlib", "-L", f"dependency={work}"]
        previous = base.strict([*positive, "--crate-name", "receipt_observer", *imports, "--no-cheating", "--compile",
                                "--export", work/"observer.vir", base.CODE], work)
        verify = [*positive, "--crate-name", "finite_receipt_program", *imports, "--import",
                  f"receipt_observer={work}/observer.vir", "--extern", f"receipt_observer={work}/libreceipt_observer.rlib"]
        code = CODE.read_text()
        article = work / CODE.name
        article.write_text(code)
        interpreter = base.strict([*verify, "--no-cheating", "--compile", article], work)
        base.capture([rustc, "--edition=2021", "-O", VECTORS, "--extern", f"receipt_observer={work}/libreceipt_observer.rlib",
                      "--extern", f"finite_receipt_program={work}/libfinite_receipt_program.rlib",
                      "-L", f"dependency={verus.parent}", "-L", f"dependency={work}", "-o", work/"vectors"], work)
        runtime = json.loads(base.capture([work/"vectors"], work)[1])
        if not (0<runtime["accepted"]<runtime["guesses"]==runtime["complements"]
                and 0<runtime["ignored_cut_changes"]<runtime["revisits"]<runtime["polls"]
                and runtime["digest_boundaries"]==384 and min(runtime["halts"], runtime["budget_stops"], runtime["instruction_cap_stops"])>0):
            raise ValueError("incomplete bytecode execution coverage")
        failures = {}
        for label, (function, old, new) in CONTROLS.items():
            if code.count(old)!=1:
                raise ValueError("changed mutation target: "+label)
            article.write_text(code.replace(old,new))
            status, log = base.capture([*verify, "--verify-root", "--verify-function", function, article], work, ok=False)
            semantic = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)$",log,re.M)
            if (not status or not semantic or not re.search(r"finite_receipt_program\.rs:\d+:\d+",log)
                    or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                    or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E",log,re.I)):
                raise ValueError("missing semantic failure for "+label+"\n"+log)
            failures[label]={"function":function,"diagnostic":semantic[1]}
        return {"strict_boundary":boundary,"strict_two_poll_observer":previous,"strict_program":interpreter,
                "runtime":runtime,"rejected_controls":failures,
                "tools_sha256":{name:base.sha(verus.parent/name) for name in ("verus","rust_verify","vstd.vir","z3")}}


def packet():
    evidence = HERE / "executable-observer-evidence.json"
    old = json.loads(evidence.read_bytes())
    result = base.packet()
    if result != old["packet"]:
        raise ValueError("the fresh CryptoVerif game or bit-secrecy result differs from the recorded query")
    return {"two_poll_evidence_sha256":base.sha(evidence),"game_sha256":result["game_sha256"],
            "bit_secrecy":result["bit_secrecy"],"time_aliases":result["time_aliases"],
            "proved_queries":result["proved_queries"],"rejected_controls":result["rejected_controls"]}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase",choices=("source","packet"),required=True)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS",base.ROOT/".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    print(json.dumps(source(args.verus.resolve(),args.rustc) if args.phase=="source" else packet(),indent=2))
