#!/usr/bin/env python3
"""Replay the whole-prefix simulator, supported callback and replicated fair-bit reduction."""

import argparse
import json
import os
from pathlib import Path
import re
import tempfile

import check_executable_observer as base

HERE = base.HERE
SIM = "receipt_prefix_simulator"
CONTROL = {
    "zero_all_but_first_byte": ("materialize", "bytes.push(v.unwrap());", "bytes.push(if i==0 {v.unwrap()} else {0});"),
    "omit_direction": ("cursor", " && rows[i].reverse==ask.reverse", ""),
    "use_latest_write_cut": ("poll", "let w=match public.next(prefix) {None=>0,Some(original)=>original.first_cut};",
                             "let w=ask.first_cut;"),
    "return_incomplete_chunk": ("poll", "if !closed && (fields.raw", "if false && !closed && (fields.raw"),
    "drop_complement": ("complete", "guess:complement!=b", "guess:b"),
    "apply_single_poll_horizon": ("exposure", "maximum*cap<u64::MAX {maximum*cap}", "maximum*cap<u64::MAX {cap}"),
    "skip_later_payload_bytes": ("fold_bytes", "acc^=v[i];", "if i==0 {acc^=v[i];}"),
}

def source(verus,rustc):
    names=("confined_boundary","receipt_observer","finite_receipt_program","causal_receipt_driver",SIM)
    paths=[base.ROOT/"tee/boundary/src/lib.rs",*[HERE/(n+".rs") for n in names[1:]]]
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        deps=["-L",f"dependency={work}"]
        verified={}
        for name,article in zip(names,paths):
            cmd=[verus,"--crate-type","lib","--crate-name",name,"--num-threads","1","--triggers-mode","silent",
                 "--out-dir",work,*deps]
            verified[name]=base.strict([*cmd,"--no-cheating","--compile","--export",work/(name+".vir"),article],work)
            deps+=["--import",f"{name}={work}/{name}.vir","--extern",f"{name}={work}/lib{name}.rlib"]
        vectors=HERE/"receipt_prefix_vectors.rs"
        base.capture([rustc,"--edition=2021","-O",vectors,"--extern",f"{SIM}={work}/lib{SIM}.rlib",
                      "--extern",f"receipt_observer={work}/libreceipt_observer.rlib",
                      "-L",f"dependency={verus.parent}","-L",f"dependency={work}","-o",work/"vectors"],work)
        runtime=json.loads(base.capture([work/"vectors"],work)[1])
        if (not 0<runtime["histories_accepted"]<runtime["cases"]==runtime["complements"]
                or min(runtime["short_replies"],runtime["waits"],runtime["early_guesses"],runtime["returned_bytes"])==0
                or runtime["replies"]!=runtime["causal_steps"] or runtime["different_byte_decisions"]!=32):
            raise ValueError("incomplete public-history coverage")
        original=paths[-1].read_text()
        mutation=work/(SIM+".rs")
        failures={}
        for label,(f,old,new) in CONTROL.items():
            if original.count(old)!=1:
                raise ValueError("changed mutation selector: "+label)
            mutation.write_text(original.replace(old,new))
            status,log=base.capture([*cmd,"--verify-root","--verify-function",f,mutation],work,ok=False)
            semantic=re.search(r"^error: (precondition not satisfied|postcondition not satisfied|assertion failed|invariant not satisfied[^\n]*)$",log,re.M)
            if (not status or not semantic or not re.search(r"receipt_prefix_simulator\.rs:\d+:\d+",log)
                    or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                    or re.search(r"rlimit|timeout|timed? ?out|resource limit|error\[E",log,re.I)):
                raise ValueError("missing semantic rejection for "+label+"\n"+log)
            failures[label]={"function":f,"diagnostic":semantic[1]}
        pins=[*paths[1:],vectors,Path(__file__).resolve(),HERE/"check_executable_observer.py",
              HERE/"executable-observer-evidence.json",HERE/"finite-receipt-program-evidence.json",HERE/"causal-receipt-driver-evidence.json"]
        pins.extend(sorted((base.ROOT/"tee/boundary/src").glob("*.rs")))
        return {"verified":verified,"runtime":runtime,"rejected_controls":failures,
                "inputs_sha256":{str(p.relative_to(base.ROOT)):base.sha(p) for p in sorted(pins)},
                "tools_sha256":{n:base.sha(verus.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")}}


def packet():
    original=HERE/"executable-observer-evidence.json"
    before=json.loads(original.read_bytes())["packet"]
    actual=base.packet()
    if before!=actual:
        raise ValueError("fresh replicated packet model or proof differs from the qualified game")
    import hashlib
    return {"complete_query":str(original.relative_to(base.ROOT)),"complete_query_sha256":base.sha(original),
            "game_sha256":actual["game_sha256"],"bit_term_sha256":hashlib.sha256(actual["bit_secrecy"].encode()).hexdigest(),
            "time_alias_count":len(actual["time_aliases"]),"queries":actual["proved_queries"],"control":actual["rejected_controls"]}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase",required=True,choices=("source","packet"))
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS",base.ROOT/".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    print(json.dumps(source(args.verus.resolve(),args.rustc) if args.phase=="source" else packet(),indent=2,sort_keys=True))
