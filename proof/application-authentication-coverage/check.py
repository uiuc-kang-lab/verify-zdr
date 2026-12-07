"""Check partial application authentication on the exact prior endpoint proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENT=HERE.parent/"application-authentication-bound"
PREVIOUS=runpy.run_path(str(PARENT/"check.py"))
PIN="94666acd17cc73d95b9cf2eedf9f3d68e332fc55e5e1e6c2183370ea68ed43f8"
FILES={"coverage_transport":"coverage.rs","coverage_source":"source.rs"}
CONTROLS=(
    ("omit game column conservation","coverage_transport","transport",
     "col(ns.len(),f,j)<= (#[trigger] gs[j]).weight*native_total(ns)","(#[trigger] gs[j]).weight>=0"),
    ("omit the ordered event comparison","coverage_transport","edge",
     "(#[trigger] n.calls[i]).events==g.events","(#[trigger] n.calls[i]).events.len()>=0"),
    ("treat a censored release as represented","coverage_transport","edge",
     "n.selected && !n.censored","n.selected"),
    ("discard unmatched selected mass","coverage_transport","transport",
     "(ns[i].weight*game_total(gs)-row(gs.len(),f,i)) as nat","0nat"),
    ("charge only the response risk","coverage_transport","finish",
     "let x=(ci+cr-overlap) as nat","let x=(ci-overlap) as nat"),
    ("price full-game response on native mass","coverage_source","partial_application",
     "response,rc,transport::failures(gs,Query::InitiatorReceives,fd),b)",
     "response,rc,transport::failures(gs,Query::InitiatorReceives,fd),transport::native_total(ns))"),
    ("charge a game intersection twice as a credit","coverage_transport","finish",
     "let x=(ci+cr-overlap) as nat","let x=(ci+cr-2*overlap) as nat"),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    prior=json.loads((PARENT/"evidence.json").read_bytes())
    if sha(PARENT/"evidence.json")!=PIN:
        raise ValueError("changed application bound")
    for group in ("inputs_sha256","parents_sha256"):
        for name,pin in prior[group].items():
            if sha(ROOT/name)!=pin:
                raise ValueError("changed parent source "+name)
    lib=PREVIOUS["STAGE"]["stage"](work/"application")
    if PREVIOUS["tree"](lib)!=prior["staged_modules_sha256"]:
        raise ValueError("different prior staged application")
    with lib.open("a") as out:
        for module,source in FILES.items():
            target=lib.with_name(module+".rs")
            if target.exists():
                raise ValueError("duplicate staged module")
            shutil.copyfile(HERE/source,target)
            out.write("\n#[cfg(verus_keep_ghost)] pub mod "+module+";\n")
    return prior,lib


def verify(work,v):
    prior,lib=stage(work)
    for name,pin in prior["tools_sha256"].items():
        if sha(v.parent/name)!=pin:
            raise ValueError("different prover "+name)
    flags=[v,"--crate-type","lib","--num-threads","1","--rlimit","60","--triggers-mode","silent"]
    tools=PREVIOUS["RUNNER"]
    count=tools["strict"]([*flags,"--no-cheating",lib],work)
    tests=mutations(work,lib,flags,CONTROLS)
    return record(prior,lib,count,tests)


def mutations(work,lib,flags,controls):
    tools=PREVIOUS["RUNNER"]
    tests={}
    for title,module,function,old,new in controls:
        file=lib.with_name(module+".rs")
        text=file.read_text()
        if text.count(old)!=1:
            raise ValueError("ambiguous mutation "+title)
        file.write_text(text.replace(old,new))
        try:
            rc,log=tools["capture"]([*flags,"--verify-only-module",module,"--verify-function","*"+function,lib],work,ok=False)
        finally:
            file.write_text(text)
        errors=re.findall(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied|requires not satisfied)$",log,re.M)
        if (not rc or not errors or module+".rs:" not in log or re.search(r"error\[E|resource limit|rlimit|timed? ?out|internal error",log,re.I)
            or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)):
            raise ValueError("unexpected mutation result for "+title+"\n"+log)
        tests[title]={"function":function,"errors":sorted(set(errors))}
    return tests


def record(prior,lib,count,tests):
    inputs=[HERE/name for name in ("coverage.rs","source.rs","evaluate.py","examples.py","check.py","README.md")]
    inputs.extend([PARENT/name for name in ("check.py","stage.py","events.rs","bound.rs","evaluate.py","examples.py")])
    scope={
        "theorem":"coverage_source::partial_application",
        "native_population":"separate weighted law of monitored source calls",
        "packet_population":"separate full unconditioned random-bit packet-game law",
        "native_weight":"A","game_weight":"B","selected_native_weight":"V",
        "directional_cost_weight":"B","integer_conversion_divisor":"B",
        "conditional_probability_denominator":"V",
        "directions":{"response":"initiator_receives","request":"responder_receives"},
        "column_occupancy_limit":"game_row_weight * A","row_occupancy_limit":"native_row_weight * B",
        "union_game_cap":"min(B, I + R - game_intersection)",
        "native_ticket_cap":"min(V, floor((unmatched + covered_other_sends + A * union_game_cap) / B))",
        "unmatched_censored_verified":"coverage_transport::censored_mass",
        "production_probability":None,
    }
    return {"scope":scope,"parents_sha256":{str((PARENT/"evidence.json").relative_to(ROOT)):PIN},"tools_sha256":prior["tools_sha256"],
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs},"strict_verus":count,
            "parent_stage_sha256":hashlib.sha256(json.dumps(prior["staged_modules_sha256"],sort_keys=True,separators=(",",":")).encode()).hexdigest(),
            "staged_sha256":{p.name:sha(p) for p in (lib,*(lib.with_name(m+".rs") for m in FILES))},
            "semantic_controls":tests,"synthetic_example":runpy.run_path(str(HERE/"examples.py"))["exercise"]()}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    cli.add_argument("--check",action="store_true")
    args=cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="authentication-coverage-") as tmp:
        result=verify(Path(tmp),args.verus.resolve())
    text=json.dumps(result,indent=2,sort_keys=True)+"\n"
    if args.check and text!=(HERE/"evidence.json").read_text():
        raise SystemExit("different coverage evidence")
    print(text,end="")
