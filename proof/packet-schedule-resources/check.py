"""Replay scheduler accounting, original authentication arithmetic, execution and semantic controls."""
import argparse
import ast
from copy import deepcopy
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from evaluate import AUTH_RECEIPT, evaluate, predecessor
from stage import DEFAULT_ROOT, HERE, PARENT, PARENT_SHA, digest, replace, require_hash, stage


EXPECTED = ("complete [1,1,1,1,3,2,1]; failed-finish [0,0,0,0,3,2,1]; "
            "quota-stop [0,0,0,0,1,1,0]; command-stop [0,0,0,0,0,0,0]")

# Each change must fail the named obligation with a semantic verification diagnostic.
CONTROLS = {
    "skip_silent_first": ("flight_history.rs", "FlightHistory::first",
        "self.meter.record(call);\n        let Some(flight) = self.game.first(call) else { return FirstResult::Silent(call) };",
        "let Some(flight) = self.game.first(call) else { return FirstResult::Silent(call) };\n        self.meter.record(call);"),
    "skip_silent_responder": ("flight_history.rs", "FlightHistory::responder",
        "self.meter.record(call);\n        let reply = self.game.respond(call, peer);",
        "let reply = self.game.respond(call, peer);\n        if reply.is_some() { self.meter.record(call); }"),
    "skip_silent_application": ("flight_history.rs", "FlightHistory::application",
        "self.meter.record(call);\n        let output = self.game.apply(call, input);",
        "let output = self.game.apply(call, input);\n        if !matches!(output, Out::Silent) { self.meter.record(call); }"),
    "charge_an_extra_call_on_read": ("application_scheduler.rs", "Scheduler::perform_observed",
        "PublicStep::Applied(self.read_first(id,t)),",
        "{ self.respond(id); PublicStep::Applied(self.read_first(id,t)) },"),
    "admit_one_extra_call": ("application_scheduler.rs", "Quota::tick",
        "if counts[i] >= self.limits[i]", "if counts[i] > self.limits[i]"),
    "restart_latched_scheduler": ("application_scheduler.rs", "Quota::tick",
        "if self.stopped { return None; }", "if false { return None; }"),
    "do_not_debit_command_horizon": ("application_scheduler.rs", "Quota::tick",
        "self.remaining = Some(left - 1);", "self.remaining = Some(left);"),
    "include_zero_weight_unrepresented_run": ("application_scheduler.rs", "population",
        "if rows.last().weight>0 && before<now", "if before<now"),
    "drop_directional_cv_probability": ("application_scheduler.rs", "authentication_mass",
        "weight(rows,true)*actual.den<=weight(rows,false)*actual.numerator(terms),", "true,"),
}


def mutation_checks(work, entry, flags, capture):
    controls = {}
    for name, (file, method, before, after) in CONTROLS.items():
        source = entry.with_name(file)
        original = source.read_bytes()
        try:
            replace(source, before, after)
            mutated = source.read_text()
            starts = list(re.finditer(r"^ *(?:pub )?(?:proof )?fn (\w+)[<(]", mutated, re.M))
            name_part = method.rsplit("::",1)[-1]
            matches = [i for i,m in enumerate(starts) if m[1]==name_part]
            if len(matches)>1:
                matches = [i for i in matches if "pub fn" in starts[i][0]]
            if len(matches)!=1:
                raise ValueError("ambiguous checked method " + method)
            idx = matches[0]
            end = starts[idx+1].start() if idx+1<len(starts) else len(mutated)
            lo,hi = (mutated.count("\n",0,offset)+1 for offset in (starts[idx].start(),end))
            status, log = capture([*flags, entry], work, ok=False)
        finally:
            source.write_bytes(original)
        errors = re.findall(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)\n"
                            r"\s*--> [^\n]*" + re.escape(file) + r":(\d+):\d+", log,re.M)
        diagnostic = [kind for kind,line in errors if lo<=int(line)<hi]
        summary = re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?$", log, re.M)
        if not status or not diagnostic or not summary or re.search(r"timeout|timed out|resource limit|error\[E", log, re.I):
            raise ValueError(f"expected proof failure in {method} for {name}\n{log}")
        controls[name] = {"method":method,"semantic_errors":sorted(set(diagnostic))}
    return controls


def native(work, entry, verus, rustc, root, capture):
    packets = root / "proof/noise-packets"
    shutil.copyfile(packets / "application_scheduler_vectors.rs",work / "application_scheduler_vectors.rs")
    shutil.copyfile(HERE / "vectors.rs",work / "vectors.rs")
    deps = ["--edition=2021", "-L", f"dependency={verus.parent}"]
    capture([rustc, *deps, "--crate-type", "rlib", "--crate-name", "application_scheduler",
             "--extern", f"vstd={verus.parent}/libvstd.rlib", "--out-dir", work, entry],work)
    capture([rustc, *deps, "--extern", f"application_scheduler={work}/libapplication_scheduler.rlib",
             "-o", work/"vectors", work/"vectors.rs"],work)
    _, report = capture([work/"vectors"],work)
    if report.strip() != EXPECTED:
        raise ValueError("different scheduler vectors: " + report)
    return report.strip()


def original_value(node, environment):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.Name):
        return environment[node.id]
    if isinstance(node, ast.BinOp):
        left = original_value(node.left,environment)
        right = original_value(node.right,environment)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.Pow) and isinstance(right,int) and right >= 0:
            return left ** right
    raise ValueError("unexpected operator in the outer cost expression")


def numerical(root):
    cost = predecessor(root)
    ports = sorted(cost.risk.resources.PORTS)
    if list(cost.risk.COUNTS) != ["#" + p for p in ports] + ["n_C","n_M","n_S"]:
        raise ValueError("numerical resource order changed")
    enum = re.search(r"pub open spec fn ordinal.*?\n\}", (HERE/"meter.rs").read_text(), re.S)[0]
    for i,p in enumerate(ports):
        if f"Input::{cost.risk.resources.PORTS[p][0]} => {i}" not in enum:
            raise ValueError("different port in the executable count order: " + p)
    weight = 2**64
    reports = {}
    for query in cost.QUERIES:
        document = cost.template(query,5,9,7)
        primitive_risks = {}
        for i,(family,row) in enumerate(sorted(document["primitive_upper"].items())):
            row.update(upper=f"{i+1}/{2**48}",basis="synthetic arithmetic vector")
            primitive_risks[family] = Fraction(row["upper"])
        document["hashoutput_cardinality"] = {"lower":2**121,"basis":"synthetic arithmetic vector"}
        primitive_risks[cost.risk.RECIPROCAL] = Fraction(1,2**121)
        highs = dict.fromkeys(ports,2**64-1)
        base = evaluate(document,highs,weight,root)
        if Fraction(base["numerator"],base["denominator"]) != cost.risk_upper(document):
            raise ValueError("unconstrained quota must recover original authentication expression")
        chosen = dict(zip(ports,[1,4,2,0,3,1,2]))
        report = evaluate(document,chosen,weight,root)
        ledger = json.loads(cost.CONCLUSIONS.read_bytes())["queries"][query]
        calls, tree = cost.risk.parse_outer(ledger["bound"])
        env = {f"count_{i}":report["outer_caps"][name] for i,name in enumerate(cost.risk.COUNTS)}
        env.update({f"leaf_{i}":primitive_risks[call.partition("(")[0]] for i,call in enumerate(calls)})
        actual = original_value(tree,env)
        if actual != Fraction(report["numerator"],report["denominator"]) or not actual < cost.risk_upper(document):
            raise ValueError("quota substitution failed independent original-tree evaluation")
        if report["failure_tickets_upper"] != min(weight,weight*actual.numerator//actual.denominator):
            raise ValueError("wrong integer upper bound")
        if base["primitive_domain_sha256"] != report["primitive_domain_sha256"]:
            raise ValueError("changed the primitive time/query uniformity assumption")
        reports[query] = {
            "wide_caps":base["outer_caps"], "quota_caps":report["outer_caps"], "weight":weight,
            "wide_tickets":base["failure_tickets_upper"], "quota_tickets":report["failure_tickets_upper"],
            "quota_rational":[actual.numerator,actual.denominator], "expression_sha256":ledger["bound_sha256"],
        }
    wrong_domain = deepcopy(document)
    wrong_domain["domain"]["query_domains"] = {}
    for invalid, limits in ((document,{}),(document,chosen|{ports[0]:True}),(wrong_domain,chosen)):
        try:
            evaluate(invalid,limits,weight,root)
        except ValueError:
            pass
        else:
            raise ValueError("invalid quota or primitive domain passed")
    return ports,reports


def check(work, root, verus, rustc):
    entry = stage(work,root)
    from check_executable_observer import capture, strict
    packets = root / "proof/noise-packets"
    prior = json.loads((packets/PARENT).read_bytes())
    for name, expected in prior["tools_sha256"].items():
        require_hash(verus.parent/name,expected)
    flags = [verus, "--crate-name","application_scheduler","--crate-type","lib","--no-cheating",
             "--num-threads","1","--triggers-mode","silent","--out-dir",work]
    count = strict([*flags,entry],work)
    if count != 230:
        raise ValueError(f"expected 230 verified obligations, got {count}")
    report = native(work,entry,verus,rustc,root,capture)
    ports, costs = numerical(root)
    controls = mutation_checks(work,entry,flags,capture)
    auth = root / "proof/packet-authentication-cost/evidence.json"
    auth_evidence = json.loads(auth.read_bytes())
    parents = dict(auth_evidence["parents_sha256"])
    parents[str(auth.relative_to(root))] = AUTH_RECEIPT
    parents["proof/noise-packets/"+PARENT] = PARENT_SHA
    for name,pin in parents.items():
        require_hash(root/name,pin)
    own_files = ["stage.py","contracts.py","meter.rs","quota.rs","probability.rs","evaluate.py",
                 "vectors.rs","check.py","README.md"]
    return {
        "source_revision":"e9708fa441d7b8fe4c8f9f631d214f7ba82b1ab8",
        "parents_sha256":parents,"game_sha256":auth_evidence["game_sha256"],
        "charged_ports":ports,"replication_order":["n_C","n_M","n_S"],
        "ordinary_scheduler":"Actual first, responder and application backend calls. Refusals, partial I/O, setup and local receipt decisions charge zero traffic inputs. All returned and silent backend activations charge one.",
        "quota_scheduler":"Quota owns the normal scheduler, gates the next potentially active port before it runs, checks the optional public command horizon, latches on exhaustion and returns the original public result when run. Caps apply uniformly to every admitted adaptive sequence.",
        "probability_scope":"Conditional whole unconditioned original game, common bit and feasible adversary with represented complete support, matching oracle activations, justified times and uniform primitive leaves. Production population fit and a deployment probability are outstanding.",
        "strict_including_dependencies":count,"fixture_scope":"compiled ordinary Rust scheduler with an independent test backend",
        "native_vectors":report,"semantic_controls":controls,
        "numerical_vectors":costs,"tools_sha256":prior["tools_sha256"],
        "rustc":capture([rustc,"-Vv"],work)[1].strip(),
        "inputs_sha256":{"proof/packet-schedule-resources/"+name:digest(HERE/name) for name in own_files},
        "staged_sha256":{p.name:digest(p) for p in sorted(entry.parent.glob("*.rs"))},
    }


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root",type=Path,default=DEFAULT_ROOT)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    parser.add_argument("--work",type=Path,help="optional dedicated build directory")
    args=parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or supply --verus")
    if args.work:
        args.work.mkdir(exist_ok=True,parents=True)
        result=check(args.work.resolve(),args.source_root.resolve(),args.verus.resolve(),args.rustc)
    else:
        with tempfile.TemporaryDirectory(prefix="packet-schedule-resources-") as scratch:
            result=check(Path(scratch),args.source_root.resolve(),args.verus.resolve(),args.rustc)
    print(json.dumps(result,indent=2,sort_keys=True))
