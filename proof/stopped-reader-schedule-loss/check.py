"""Verify application and physical reader together, then run the common decoder on archive cuts."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from reader_cases import cases
from reader_stage import add

HERE = Path(__file__).resolve().parent
PREFIX = "proof/stopped-reader-schedule-loss/"
LITERAL = "proof/observed-full-byte-driver/evidence.json"
PHYSICAL = "proof/stopped-committed-reader/evidence.json"
TCP = "proof/committed-tcp-reader/evidence.json"
PINS = {
    LITERAL: "6025bbcfec1ab54c5e19533780011c578461bea15e487e0293b7eaf4e89df38e",
    PHYSICAL: "34795b1483093e063dc0adf5f91cf909ebc6b0e0f1948b86462c52a4b0609351",
    TCP: "f4c3617e584b7f0668af6f44854e6973f0155c0bfa885bc21f99cf89b7c56108",
}
LOCAL = ("application.rs", "reader_cases.py", "check.py", "compare.rs", "diagnostic.rs",
         "physical.rs", "README.md", "runner.rs", "reader_stage.py")
CONTROLS = (
    ("ignore_stop", "compare", "schedule_loss", "prefix", "if done {None} else", "if false {None} else"),
    ("pending_is_eof", "compare", "schedule_loss", "prefix", "(None,Some(_))=>Some(Cause::ExtraReturn)", "(None,Some(_))=>None"),
    ("erase_missing_return", "compare", "schedule_loss", "prefix", "(Some(_),None)=>Some(Cause::MissingReturn)", "(Some(_),None)=>None"),
    ("drop_terminal_bit", "compare", "schedule_loss", "prefix", "ob::item(a)!=m", "ob::item(a).token!=m.token"),
    ("accept_wrong_literals", "compare", "schedule_loss", "prefix", "generated!=Some(a.token)", "generated.is_none()"),
    ("double_charge", "compare", "schedule_loss", "counted", "schedule==(f.cause!=Cause::Payload)", "schedule || f.cause==Cause::Payload"),
    ("assign_larger_collision_mass", "compare", "schedule_loss", "ambiguous", ">=if u<v{u}else{v}", ">=if u<v{v}else{u}"),
    ("erase_observed_stop", "physical", "physical_schedule", "read_only", "by_rule:c.done()", "by_rule:false"),
    ("skip_ordinary_byte_comparison", "diagnostic", "reader_diagnostic", "same",
     "if a.bytes[i]!=b.bytes[i]", "if false"),
)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load(name, path):
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read(root, verus):
    records = {}
    for rel, expected in PINS.items():
        require(sha(root / rel) == expected, "different direct parent " + rel)
        records[rel] = json.loads((root / rel).read_bytes())
    # For executable parent articles recompute their committed source hashes. The
    # separate native receipt is a measurement input and never launches a guest here.
    for rel in (PHYSICAL, LITERAL):
        for section in ("inputs_sha256", "parents_sha256"):
            for path, expected in records[rel][section].items():
                require(sha(root / path) == expected, "changed parent source " + path)
        for tool, expected in records[rel]["tools_sha256"].items():
            require(sha(verus.parent / tool) == expected, "different verifier " + tool)
    require(records[PHYSICAL]["images"] == records[TCP]["images"], "different native identities")
    require(subprocess.check_output(["rustc", "-V"], text=True).strip() == records[LITERAL]["rustc"],
            "different Rust compiler")
    return records


def run(args, cwd, success=True):
    p = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=650)
    if success:
        require(p.returncode == 0, p.stdout)
    return p


def controls(entry, flags):
    result = {}
    for name, source, module, function, old, changed in CONTROLS:
        path = entry.with_name("reader_" + source + ".rs")
        src = path.read_text()
        require(src.count(old) == 1, "ambiguous mutant " + name)
        path.write_text(src.replace(old, changed))
        try:
            p = run([*flags, "--verify-only-module", module, "--verify-function", "*" + function, entry],
                    entry.parent, False)
        finally:
            path.write_text(src)
        diag = re.search(r"^error: (assertion failed|(?:precondition|postcondition) not satisfied|invariant not satisfied at end of loop body)", p.stdout, re.M)
        require(p.returncode != 0 and diag and path.name + ":" in p.stdout
                and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", p.stdout)
                and not re.search(r"error\[E|internal error|timed out|resource limit|no function", p.stdout),
                name + "\n" + p.stdout)
        result[name] = dict(function=module + "::" + function, diagnostic=diag[1])
    return result


def parents(root):
    literal = load("literal_reader_schedule_parent", (root / LITERAL).with_name("check.py"))
    physical = load("committed_reader_schedule_parent", (root / PHYSICAL).with_name("check.py"))
    return literal, physical


def extend(physical, records, entry, root, complete):
    key = "staged_application_sha256" if complete else "staged_executable_sha256"
    require(sha(entry) == records[LITERAL][key], "different frozen literal stage")
    add(entry, root, physical, complete)
    proof_hashes = records[PHYSICAL]["staged_sha256"]
    for name in ("effects.rs", "multiplexed_session_relay.rs", "observer.rs", "fragment_driver.rs"):
        require(sha(entry.with_name(name)) == proof_hashes[name], "different physical stage " + name)


def stage(root, work, verus, records, complete):
    literal, physical = parents(root)
    loaded = literal.parents(root, verus)
    if complete:
        entry, flags = literal.stage_full(root, work, verus, literal.read(root, verus), loaded)
    else:
        entry, flags = literal.stage_light(root, work, verus, loaded)
    extend(physical, records, entry, root, complete)
    return entry, flags


def vectors(work, verus, records):
    exe = work / "compare-cuts"
    run(["rustc", "--edition=2021", "--extern", f"full_socket={work}/libfull_socket.rlib",
         "-L", f"dependency={verus.parent}", "-o", exe, HERE / "runner.rs"], work)
    return cases(exe, records[TCP])


def receipt(root, verus, records, counts, full, small, nfull, nsmall, rejections, runtime):
    require(counts == [records[LITERAL]["strict_prerequisites"], records[LITERAL]["strict_query_driver"]],
            "incomplete verified dependencies")
    return {
        "schema": "stopped-reader-schedule-loss-v1",
        "source_revision": "6c4a57d5df9713142eaac2a52d0aef40fe8cf13b",
        "parents_sha256": PINS, "inputs_sha256": {PREFIX + name: sha(HERE / name) for name in LOCAL},
        "images": records[TCP]["images"], "game_sha256": records[PHYSICAL]["packet_game_sha256"],
        "tools_sha256": records[PHYSICAL]["tools_sha256"], "rustc": records[LITERAL]["rustc"],
        "strict_imports": counts, "strict_application": nfull, "strict_executable": nsmall,
        "staged_application_sha256": sha(full), "staged_executable_sha256": sha(small),
        "common_stage_sha256": {name: sha(small.with_name(name)) for name in
                                ("reader_compare.rs", "reader_diagnostic.rs", "reader_physical.rs",
                                 "observer.rs", "multiplexed_session_relay.rs", "literal_observation.rs")},
        "semantic_controls": rejections, "runtime": runtime,
        "scope": {
            "application": "reader_application::complete", "realization": "physical_schedule::read_only",
            "weighted_bound": "schedule_loss::counted", "ambiguity_bound": "schedule_loss::ambiguous",
            "physical_measure": "same positive source row has a qualified FIFO realization",
            "buckets": ["MissingReturn", "ExtraReturn", "Label", "Payload"], "first_only": True,
            "passive_owner_projection": True, "one_shared_simulator": True, "exact_coded_word_required": False,
            "per_arm_additional_numerator": "2*W*N*(schedule+payload)",
            "per_arm_denominator": "2*A*W*N", "direct_additional_numerator": "W*(B*EL+A*ER)",
            "direct_denominator": "2*A*B*W", "middle_terms": 1, "pending_is_public_terminal": False,
            "coding_rule_discloses_ghost_commits": False, "prior_write_generation_cost_retained": True,
            "separate_adaptive_feedback_requires_prefix_realization": True,
            "universal_os_law": None, "deployment_schedule_probability": None,
        },
    }


def build(root, work, verus):
    records = read(root, verus)
    literal, _ = parents(root)
    sampler = literal.parents(root, verus)[-1][1]
    counts = [sampler.ir.parent.prior.joint.dependencies(work, verus), sampler.ir.parent.driver(work, verus)]
    full, flags = stage(root, work, verus, records, True)
    nfull = literal.positive(full, flags, False)
    small, light_flags = stage(root, work, verus, records, False)
    nsmall = literal.positive(small, light_flags, True)
    runtime = vectors(work, verus, records)
    rejected = controls(small, light_flags)
    return receipt(root, verus, records, counts, full, small, nfull, nsmall, rejected, runtime)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=HERE.parents[1])
    parser.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.verus is None:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="reader-schedule-") as tmp:
        result = build(args.sources.resolve(), Path(tmp), args.verus.resolve())
    data = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    if args.check:
        require(data == (HERE / "evidence.json").read_bytes(), "receipt differs")
        print("Verified", hashlib.sha256(data).hexdigest())
    else:
        sys.stdout.buffer.write(data)


if __name__ == "__main__":
    main()
