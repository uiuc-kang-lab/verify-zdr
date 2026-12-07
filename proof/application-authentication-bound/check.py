#!/usr/bin/env python3
"""Replay the active channel, packet correspondences and finite application bound."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGE = runpy.run_path(str(HERE / "stage.py"))
ACTIVE, ORIGIN, COST = (STAGE[k] for k in ("ACTIVE", "ORIGIN", "COST"))
RUNNER = runpy.run_path(str(HERE.parent / "offer-qualification/check.py"))
CONTROLS = (
    ("use request origin for an accepted response", "application_authentication", "origin",
     "cv::sender(q,o.steps[j]->Other_0)", "cv::sender(Query::ResponderReceives,o.steps[j]->Other_0)"),
    ("omit disagreement with the complete game trace", "application_authentication", "application",
     "||| history(p,o)!=game", "||| false"),
    ("use only selected mass to quantize response risk", "application_authentication_bound", "priced",
     "math::epsilon(w,response.numerator", "math::epsilon(selected,response.numerator"),
    ("omit the request failure cap", "application_authentication_bound", "priced",
     "+ math::epsilon(w,request.numerator(terms::request()),request.den)", "+ 0nat"),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(lib):
    return {str(path.relative_to(lib.parent)):sha(path) for path in sorted(lib.parent.rglob("*.rs"))}


def qualify(verus, work):
    lib = STAGE["stage"](work / "source")
    prior = json.loads((COST / "evidence.json").read_bytes())
    if any(sha(verus.parent / k) != v for k,v in prior["tools_sha256"].items()):
        raise ValueError("different Verus tool package")
    flags = [verus,"--crate-type","lib","--num-threads","1","--rlimit","60","--triggers-mode","silent"]
    count = RUNNER["strict"]([*flags,"--no-cheating",lib],work)
    controls = {}
    for label,module,function,old,new in CONTROLS:
        path = lib.with_name(module + ".rs")
        source = path.read_text()
        path.write_text(RUNNER["once"](source,old,new))
        try:
            status, log = RUNNER["capture"]([*flags,"--verify-only-module",module,"--verify-function","*"+function,lib],
                                            work,ok=False)
        finally:
            path.write_text(source)
        errors = re.findall(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$",log,re.M)
        if (not status or not errors or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"rlimit|resource limit|timed out|timeout|error\[E",log,re.I)):
            raise ValueError("unexpected mutation result for " + label + "\n" + log)
        controls[label] = {"function":module + "::" + function,"errors":sorted(set(errors))}
    return {"strict_verus_obligations":count, "semantic_controls":controls, "tools_sha256":prior["tools_sha256"],
            "staged_modules_sha256":tree(lib)}


def freeze(qualified, work):
    pins = json.loads((HERE / "parents.json").read_bytes())
    receipts = {}
    for folder in (ACTIVE, ORIGIN, COST):
        path = folder / "evidence.json"
        if sha(path) != pins[str(path.relative_to(ROOT))]:
            raise ValueError("different parent " + folder.name)
        data = json.loads(path.read_bytes())
        for group in ("inputs_sha256","parents_sha256"):
            for name,pin in data.get(group,{}).items():
                if sha(ROOT / name) != pin:
                    raise ValueError("different parent source " + name)
        receipts[folder] = data
    if len(receipts) != len(pins):
        raise ValueError("unexpected parent list")
    lib = STAGE["stage"](work / "joint")
    staged = tree(lib)
    parent = receipts[ACTIVE]["staged_modules_sha256"]
    added = {"packet_events.rs","application_authentication.rs","application_authentication_bound.rs",
             "cv_math.rs","cv_tickets.rs","application_query_terms.rs"}
    if (staged != qualified["staged_modules_sha256"] or set(staged) != set(parent) | added
            or any(v != staged[k] for k,v in parent.items() if k != "lib.rs")):
        raise ValueError("changed source stage outside registered application articles")
    links = {"packet_events.rs":ORIGIN / "events.rs", "cv_tickets.rs":COST / "tickets.rs",
             "cv_math.rs":HERE.parent / "ideal-attestation/packet_advantage_arithmetic.rs"}
    for name,source in links.items():
        if staged[name] != sha(source) or staged[name] not in (pins_of(receipts[ORIGIN]) | pins_of(receipts[COST])):
            raise ValueError("different event or price article " + name)
    inputs = [p for p in HERE.iterdir() if p.suffix in (".rs",".py",".md") or p.name=="parents.json"]
    inputs += [ACTIVE/"stage.py",COST/"cost.py",COST/"conclusions.json",*links.values(),
               HERE.parent/"noise-packets/check_executable_observer.py",HERE.parent/"offer-qualification/check.py"]
    return {"schema":1, **qualified, "parents_sha256":pins, "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs},
            "examples":runpy.run_path(str(HERE/"examples.py"))["exercise"](), "game_sha256":receipts[COST]["game_sha256"],
            "expression_sha256":receipts[COST]["expression_sha256"],
            "theorems":["application_authentication::application","application_authentication_bound::population",
                        "application_authentication_bound::priced"],
            "full_game_weight_for_both_queries": True, "multiple_releases_per_trial": True,
            "requires_law_embedding_and_covered_game_costs": True, "full_run_match_may_be_later": True,
            "production_probability": None}


def pins_of(data):
    return set(data["inputs_sha256"].values())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="application-authentication-") as tmp:
        work = Path(tmp)
        record = freeze(qualify(args.verus.resolve(),work),work)
    text = json.dumps(record,sort_keys=True,indent=2)+"\n"
    if args.check and text != (HERE/"evidence.json").read_text():
        raise SystemExit("different application authentication evidence")
    print(text,end="")
