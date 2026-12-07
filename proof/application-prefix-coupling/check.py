"""Verify local finite coupling in the actual joint guessing bound and original queue controllers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from examples import examples

HERE = Path(__file__).resolve().parent
BASE = "4221dceeafae3c60721821e64b6deb885157fed4"
JOINT = "proof/ideal-attestation/joint_header_callback_bound_evidence.json"
STOP = "proof/ideal-attestation/stopped_public_observer_evidence.json"
READY = "proof/ready-delivery-scheduler/evidence.json"
PARENTS = {
    JOINT: "fbbfcd8ce4df5b371377680c5bd93a07d8f860fdcb3235f7c93e77195aa539e8",
    STOP: "e3e55dc2334d1d19c48a359fb15b441971eddbf79e3e445ef7f4ba6ddd070929",
    READY: "5e1e15596451cbbeeae5e49be98e84cb1a7427630e006b303cf2f37b22fd262a",
}
ARTICLES = ("coupling.rs", "flow.rs", "budget.rs", "application.rs")
CONTROLS = (
    ("prefix_budget", "budget", "coupling.rs", "erase_branch_conservation",
     "ks.no_duplicates() && sum(ks,alloc)<=m", "ks.no_duplicates()"),
    ("application_prefix", "common", "coupling.rs", "credit_unobserved_tail",
     "else if n==0 {0} else {", "else if n==0 {m} else {"),
    ("application_prefix", "common", "coupling.rs", "freeze_an_active_cut",
     "else if c.done() {if f(c){m}else{0}}", "else if true {if f(c){m}else{0}}"),
    ("prefix_flow", "normalized", "flow.rs", "ignore_reference_next_marginal",
     "requires fits(q,m,l,li),fits(q,m,r,ri),", "requires fits(q,m,l,li),"),
    ("prefix_flow", "local", "flow.rs", "forget_unmatched_residual",
     "+ residual(a,d)(i)*residual(b,d)(j)", "+ 0nat"),
    ("prefix_application", "application", "application.rs", "discard_right_stopping_cost",
     "+eps+right.limit(setup,n)+lost(tr,s,rule,w,depth);", "+eps+right.limit(setup,n);"),
    ("prefix_application", "matches_test", "application.rs", "allow_a_different_trial_observer",
     "requires selected(ts,observer(s,rule,pre,out,feed,f)),", "requires true,"),
    ("prefix_application", "application", "application.rs", "allow_opposite_host_policy",
     "shared(ls,env,host),shared(rs,env,host),", "shared(ls,env,host),"),
)
SURFACE_CONTROLS = (
    ("hidden_readiness_counterexample", "surface.rs", "shared_address_does_not_imply_shared_choice",
     "TwoHandles::decision(0,b)==Choice::Serve(1)", "TwoHandles::decision(0,b)==Choice::Serve(0)"),
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pinned(path, expected):
    if digest(path) != expected:
        raise ValueError(f"input digest changed for {path}")


def parents(root, verus):
    result = {}
    for name, pin in PARENTS.items():
        path = root / name
        pinned(path, pin)
        result[name] = record = json.loads(path.read_bytes())
        for key in ("inputs_sha256", "parents_sha256", "parent_sha256"):
            for n, h in record.get(key, {}).items():
                pinned(root / n, h)
        for n, h in record["tools_sha256"].items():
            pinned(verus.parent / n, h)
    return result


def imports(root):
    sys.path.insert(0, str(root / "proof/ideal-attestation"))
    import check_joint_header_callback_bound as joint
    sys.path.insert(0, str((root / READY).parent))
    import ready_stage
    return joint, ready_stage


def stage(root, work, records):
    joint, ready = imports(root)
    entry, _ = joint.stage(work / "joint")
    if joint.staged_sources(work / "joint") != records[JOINT]["staged_experiment_sha256"]:
        raise ValueError("joint application experiment changed")
    # Add only proof-local equalities to an upstream induction whose implicit lambda
    # instantiation changes with crate size. Its contract and every executable body stay identical.
    profile = entry.parent.parent / "noise-packets/header_deadline_profile.rs"
    source = profile.read_text()
    anchor = "        assert(starts(offer,obs[i].chunk@)==matches(a,Some(offer)));"
    if source.count(anchor) != 1:
        raise ValueError("changed profile induction")
    profile.write_text(source.replace(anchor, anchor + """
        assert(obs.last()==obs[i] && rows.last()==rows[i]);
        let test=|w:Attempt|if matches(w,Some(offer)){1nat}else{0nat};
        assert(hit(rows,Some(offer))==expectation(rows,test));
        assert(hit(rows.drop_last(),Some(offer))==expectation(rows.drop_last(),test));
        assert(expectation(rows,test)==expectation(rows.drop_last(),test)+rows[i].1*test(a));
        assert(rows[i].1==obs[i].tickets as nat);
        assert(score(obs,offer)==score(obs.drop_last(),offer) + if starts(offer,obs[i].chunk@){obs[i].tickets as nat}else{0nat});
        if matches(a,Some(offer)){assert(test(a)==1nat);}else{assert(test(a)==0nat);}
        assert(score(obs,offer)==hit(rows,Some(offer)));
    """))
    base_anchor = "    if obs.len()>0 {\n        assert forall|i:int| 0<=i<obs.drop_last().len() implies"
    hardened = profile.read_text()
    if hardened.count(base_anchor) != 1:
        raise ValueError("changed base case of profile induction")
    profile.write_text(hardened.replace(base_anchor, """    if obs.len()==0 {
        let test=|w:Attempt|if matches(w,Some(offer)){1nat}else{0nat};
        assert(rows.len()==0);
        assert(hit(rows,Some(offer))==expectation(rows,test));
        assert(expectation(rows,test)==0 && score(obs,offer)==0);
    }
""" + base_anchor))
    updated = profile.read_text()
    before = source.index("\n{", source.index("pub proof fn profile_mass(")) + 2
    after = source.index("\npub proof fn certify(", before)
    changed_after = updated.index("\npub proof fn certify(", before)
    if source[:before] != updated[:before] or source[after:] != updated[changed_after:]:
        raise ValueError("changed parent contract or code outside proof-only induction")
    with entry.open("a") as out:
        for name in ("stopped_public_observer.rs", "stopped_public_observer_law.rs", *ARTICLES):
            origin = HERE / name if name in ARTICLES else root / "proof/ideal-attestation" / name
            shutil.copyfile(origin, entry.with_name(name))
            out.write(f'\ninclude!("{name}");\n')
    service = ready.stage(root, work / "scheduler")
    pinned(service, records[READY]["staged_entry_sha256"])
    with service.open("a") as out:
        for name in ("surface.rs", "stopped_public_observer.rs", "observed_surface.rs"):
            origin = root / "proof/ideal-attestation" / name if name == "stopped_public_observer.rs" else HERE / name
            shutil.copyfile(origin, service.with_name(name))
            out.write(f'\ninclude!("{name}");\n')
    return entry, service


def invoke(flags, entry, target=()):
    return subprocess.run([*flags, *target, entry], cwd=entry.parent, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=400)


def positive(flags, entry):
    run = invoke(flags, entry, ["--no-cheating"])
    m = re.search(r"^verification results:: (\d+) verified, 0 errors$", run.stdout, re.M)
    if run.returncode or not m or "partial verification" in run.stdout:
        raise ValueError(run.stdout)
    return int(m[1])


def negative(flags, entry, method, source, label, old, new, module=None):
    path = entry.with_name(source)
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"ambiguous mutation {label}")
    path.write_text(text.replace(old, new))
    try:
        mode = ["--verify-only-module", module] if module else ["--verify-root"]
        run = invoke(flags, entry, [*mode, "--verify-function", "*" + method])
    finally:
        path.write_text(text)
    m = re.search(r"^error: (assertion failed|(?:postcondition|precondition|requires) not satisfied)", run.stdout, re.M)
    if (run.returncode == 0 or not m or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", run.stdout)
            or re.search(r"error\[E|timeout|timed out|resource limit", run.stdout, re.I)):
        raise ValueError(f"semantic control {label}: {run.stdout}")
    return {"theorem": method, "diagnostic": m[1]}


def flags(root, work, verus):
    joint, _ = imports(root)
    return (joint.flags(work, verus), [verus, "--num-threads", "1", "--triggers-mode", "silent",
            "--rlimit", "60", "--crate-type", "lib", "--crate-name", "application_scheduler"])


def finish(root, work, verus, prerequisites):
    records = parents(root, verus)
    if prerequisites != records[JOINT]["strict_addressed_prerequisites"]:
        raise ValueError("changed prerequisite verification")
    entry, surface = stage(root, work, records)
    law_flags, service_flags = flags(root, work, verus)
    counts = {"joint": positive(law_flags, entry), "scheduler": positive(service_flags, surface)}
    controls = {}
    for module, method, file, label, old, new in CONTROLS:
        controls[label] = negative(law_flags, entry, method, file, label, old, new, module)
    for method, file, label, old, new in SURFACE_CONTROLS:
        controls[label] = negative(service_flags, surface, method, file, label, old, new)
    controls["invent_queue_terminal"] = negative(service_flags, surface, "appended", "observed_surface.rs",
        "invent_queue_terminal", "Item{token:show(e),terminal:false})\n}", "Item{token:show(e),terminal:true})\n}", "queue_stop")
    names = ("README.md", "check.py", "examples.py", "surface.rs", "observed_surface.rs", *ARTICLES)
    return {"schema": "application-prefix-coupling-v1", "source_revision": BASE, "parents_sha256": PARENTS,
            "inputs_sha256": {"proof/application-prefix-coupling/" + n: digest(HERE / n) for n in names},
            "scheduler_game_sha256": records[READY]["game_sha256"], "tools_sha256": records[JOINT]["tools_sha256"],
            "staged_entries_sha256": {"joint": digest(entry), "scheduler": digest(surface),
                                      "explicit_parent_induction": digest(entry.parent.parent / "noise-packets/header_deadline_profile.rs")},
            "parent_induction": {"proof_only": "header_deadline::profile_mass",
                                 "original_sha256": digest(root / "proof/ideal-attestation/header_deadline_profile.rs"),
                                 "strengthened_sha256": digest(entry.parent.parent / "noise-packets/header_deadline_profile.rs"),
                                 "statement_and_all_other_source_preserved": True},
            "strict": counts, "strict_addressed_prerequisites": prerequisites, "semantic_controls": controls,
            "fixture": examples(records[READY]), "theorem": "prefix_application::application",
            "scope": {"same_environment_and_host_on_positive_tickets": True, "seed": "one fixed public seed",
                      "application_observer": "host_stream and one common stopped-cut predicate",
                      "active_laws_generated_by": "run on each arm's own finite trial law",
                      "costs": ["left prefix residual", "joint left", "one middle epsilon", "joint right", "right prefix residual"],
                      "conditional_next_marginals_per_arm": True, "archive_weights_measured": False,
                      "typed_queue_observer": ["queue_stop::release", "queue_stop::turn"],
                      "hidden_service_adds_surface_item": False, "native_timing_hidden": None,
                      "middle_epsilon_instantiated_from_scheduler_game": False,
                      "deployed_kernel_law": None, "production_probability": None}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=HERE.parents[1])
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    root, verus = args.sources.resolve(), args.verus.resolve()
    parents(root, verus)
    joint, _ = imports(root)
    with tempfile.TemporaryDirectory(prefix="prefix-coupling-") as d:
        work = Path(d)
        report = finish(root, work, verus, joint.dependencies(work, verus))
    encoded = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if args.check:
        if encoded != (HERE / "evidence.json").read_bytes():
            sys.stdout.buffer.write(encoded)
            raise ValueError("frozen evidence changed; regenerated report printed above")
        print("Verified " + hashlib.sha256(encoded).hexdigest())
    else:
        sys.stdout.buffer.write(encoded)


if __name__ == "__main__":
    main()
