#!/usr/bin/env python3
"""Check native point-addition error returns and their use by the signature verifier."""
import argparse
import hashlib
import inspect
import json
from pathlib import Path
import sys
import sympy

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/"client-p384-point-add"))
import check_add as parent
import cuts
from width import Counterexample

PREDECESSORS={"client-p384-point-add":"4b568c77d9e6d40ef81f227e4187cad35572ddf5124f479c2cb8b6be7057909e",
              "client-p384-point-mul":"70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e",
              "client-p384-point-double":"2225ad9eaf1e1999411531f838cc33c9ee63c7ed702d7d61c874e2128259f7af",
              "client-p384-verdict":"7745a0914976ed1114d6b18e00a9ed658024f9889ee3083ce2fa95a25065de9d"}
sha=lambda data:hashlib.sha256(data).hexdigest()


def parents():
    parents={}
    for name,digest in PREDECESSORS.items():
        path=HERE.parent/name/"evidence.json"
        if sha(path.read_bytes())!=digest:raise ValueError("different predecessor "+name)
        parents[name]=json.loads(path.read_bytes())
    return parents


def add_failures(elf,p):
    native="proof/client-p384-point-add/native_add.py"
    runner=cuts.stage(p["sources_sha256"][native])
    sym,code,table=parent.image(elf)
    sites={};cases={};native_steps=0
    for case in parent.cases():
        ledger={}
        call=lambda c,hook:runner(c,sym,table,parent.GROUP_METHOD,case,hook)
        success=call(code,cuts.see(ledger))
        key=".".join(map(str,case))
        if success["instructions"]!=p["paths"][key]["instructions"]:raise ValueError("different successful caller prefix")
        cases[key]=len(ledger)
        prior=set()
        for (name,lr),destination in ledger.items():
            r=call(code,cuts.failure((name,lr),sym))
            if "tail_instructions" not in r:raise ValueError("failure was never reached")
            native_steps+=r["tail_instructions"]
            entry=sites.setdefault((name,lr),{"cases":0,"tail_steps":set(),"cleanup":set(),"dest":set(),"prior":set()})
            entry["cases"]+=1;entry["tail_steps"].add(r["tail_instructions"])
            entry["cleanup"].add(",".join(r["teardown"]));entry["dest"].add(destination);entry["prior"].add("".join(sorted(prior)))
            if destination in ("X","Y","Z","point"):prior.add(destination)
    result={f"{name}@{lr:#x}":{k:sorted(v) if isinstance(v,set) else v for k,v in record.items()}
            for (name,lr),record in sites.items()}
    return {"cases":cases,"failure_cases":sum(cases.values()),"native_error_tail_steps":native_steps,
            "distinct_helper_continuations":len(result),"sites":result}


def mutation(action,why):
    try:action()
    except Counterexample as exc:
        if str(exc)!=why:raise ValueError("wrong counterexample: "+str(exc)) from exc
    else:raise ValueError("error control was accepted")
    return why


def add_controls(elf,p):
    sym,code,table=parent.image(elf)
    runner=cuts.stage(p["sources_sha256"]["proof/client-p384-point-add/native_add.py"])
    gen=("generic_odd",False,False,"left")
    tests=(
        ("report_success_after_failed_modulo",gen,"BN_add",0x3d3cfc,0x3d3d18,"f5031f2a","35008052","failure returned success"),
        ("skip_active_frame_end",gen,"BN_add",0x3d3cfc,0x3d3d20,"863cff97","1f2003d5","unbalanced context"),
        ("continue_with_null_scratch",gen,"BN_CTX_get",0x3d3958,0x3d3958,"001e00b4","1f2003d5","unexpected helper after failure"),
        ("turn_failed_halving_into_success",gen,"BN_rshift1",0x3d3d0c,0x3d3d10,"f5079f1a","f5179f1a","failure returned success"),
        ("ignore_failed_infinity_copy",("left_infinity",False,False,"separate"),"BN_copy",0x3d3430,0x3d3430,"c00000b4","1f2003d5","failure returned success"),
        ("turn_failed_equal_doubling_into_success",("equal",False,False,"right"),"ossl_ec_GFp_simple_dbl",0x3d3a18,0x3d3a18,"f503002a","35008052","failure returned success"))
    result={}
    for tag,case,helper,lr,pc,old,new,why in tests:
        if code[pc].hex()!=old:raise ValueError("changed error control site")
        changed={**code,pc:bytes.fromhex(new)}
        result[tag]=mutation(lambda:runner(changed,sym,table,parent.GROUP_METHOD,case,cuts.failure((helper,lr),sym)),why)
    return result


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("elf",type=Path)
    args.add_argument("--check",action="store_true")
    opt=args.parse_args()
    import triton
    from wnaf import callers
    pred=parents()
    proof=add_failures(opt.elf,pred["client-p384-point-add"])
    native_callers=callers(opt.elf)
    source=[*sorted(HERE.glob("*.py")),HERE/"README.md",HERE.parent/"client-p384-point-add/check_add.py",
            HERE.parent/"client-p384-point-add/native_add.py",HERE.parent/"client-p384-point-mul/check.py",
            HERE.parent/"client-p384-point-mul/mulpath.py",HERE.parent/"client-p384-order/binding.py",
            HERE.parent/"client-p384-order/width.py"]
    evidence={"schema":1,"client_sha256":parent.CLIENT,"source_revision":parent.REV,"parents_sha256":{"proof/"+n+"/evidence.json":d for n,d in PREDECESSORS.items()},
              "staged_original_sha256":cuts.HASH,"inputs_sha256":{str(s.relative_to(ROOT)):sha(s.read_bytes()) for s in source},
              "triton_sha256":sha(Path(triton.__file__).read_bytes()),"add":proof,"callers":native_callers,
              "semantic_controls":add_controls(opt.elf,pred["client-p384-point-add"]),
              "failed_output_contract":"Destination may be partially overwritten, including a destination aliased to an input. The failure tail accesses only its own stack outside ordinary cleanup helpers. No output rollback.",
              "released_ownership":"Each wNAF resource is released once; the ECDSA callback then ends/frees its own context and frees its own output point."}
    payload=json.dumps(evidence,indent=2,sort_keys=True)+"\n"
    if opt.check:
        if payload!=(HERE/"evidence.json").read_text():raise ValueError("different point-addition error receipt")
        print("P-384 point-addition error receipt matched")
    else:sys.stdout.write(payload)


if __name__=="__main__":main()
