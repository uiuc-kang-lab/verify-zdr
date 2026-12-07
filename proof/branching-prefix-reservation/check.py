"""Construct mixed stopped-prefix certificates in the full application experiment."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = "5e160489abc473f634f18ede260ca845c3e4ea77"
PREFIX = "proof/application-prefix-coupling/evidence.json"
FINAL = "proof/final-byte-prefix-credit/evidence.json"
PINS = {PREFIX: "b676c584822cb5946132c21d93d5e5bf4961352580b0c87cd7a12f8e25a38473",
        FINAL: "b4dee2dc81445fa938745591a72c6cd91e6ab48142315d166ce19da5998618b6"}
CONTROLS = (
    ("application_prefix::branching", "support", "includes", "reservation.rs",
     "hide_exhausted_words", "if w>0 && h.is_prefix_of(x) && !before.contains(e) {before.push(e)}",
     "if e.is_some() && w>0 && h.is_prefix_of(x) && !before.contains(e) {before.push(e)}"),
    ("application_prefix::branching", "proportional", "branching", "reservation.rs",
     "reserve_unscaled_event_mass", "reserve:|h:Word<E>,e:Edge<E>|b*cell(xs,h,e,any())",
     "reserve:|h:Word<E>,e:Edge<E>|cell(xs,h,e,any())"),
    ("application_prefix::branching", "right", "capacity", "reservation.rs",
     "omit_equal_conditional_rates", "requires l>0,b*l<=factor*r,lc*r==rc*l,",
     "requires l>0,b*l<=factor*r,"),
    ("application_prefix::branching", "unit", "attachment", "reservation.rs",
     "use_incompatible_ticket_units", "factor*tickets==b*whole(l,h),", "true,"),
    ("branching_root", "horizon", "sufficient", "root.rs",
     "forget_active_exhaustion", "ensures enough(rows,Seq::empty(),longest(rows)+1)",
     "ensures enough(rows,Seq::empty(),longest(rows))"),
    ("application_prefix::rounding", "cap", "largest", "rounding.rs",
     "borrow_one_extra_ticket", "raw(m,l,r,le,re)/(l*r)", "1+raw(m,l,r,le,re)/(l*r)"),
    ("branching_application", "policy", "complete", "mixed_application.rs",
     "omit_right_stopped_law", "&& shared_next(r,rb,s,rule,empty,depth)", "&& true"),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expect(condition, message):
    if not condition:
        raise ValueError(message)


def load(name, path):
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def parents(root, verus):
    data = {}
    for name, pin in PINS.items():
        path = root / name
        expect(sha(path) == pin, f"changed parent {name}")
        record = json.loads(path.read_bytes())
        data[name] = record
        for kind in ("inputs_sha256", "parents_sha256"):
            for source, digest in record[kind].items():
                expect(sha(root / source) == digest, f"changed input {source}")
        for tool, digest in record["tools_sha256"].items():
            expect(sha(verus.parent / tool) == digest, f"changed verifier {tool}")
    expect(data[FINAL]["parents_sha256"][PREFIX] == PINS[PREFIX], "different full-credit parent")
    return data


def attach_math(entry, layer):
    source = layer.read_text()
    expect(source.endswith("}\n}\n"), "changed module boundary")
    subdirectory = entry.parent / "application_prefix"
    subdirectory.mkdir(exist_ok=True)
    declarations = []
    for name, dest in (("branching", "reservation.rs"), ("rounding", "rounding.rs")):
        shutil.copyfile(HERE / dest, subdirectory / dest)
        declarations.append(f'#[path="{dest}"] pub mod {name};\n')
    layer.write_text(source[:-2] + "".join(declarations) + source[-2:])


def light_stage(root, work, records):
    parent = load("frozen_final_byte", (root / FINAL).with_name("check.py"))
    entry, staged = parent.stage(root, (root / PREFIX).parent, work / "certificate")
    expect(staged == records[FINAL]["staged_sources_sha256"], "different finite certificate stage")
    attach_math(entry, entry.with_name("application_prefix.rs"))
    shutil.copyfile(HERE / "root.rs", entry.with_name("root.rs"))
    with entry.open("a") as out:
        out.write('\ninclude!("root.rs");\n')
    return entry


def stage(root, work, records, verus):
    parent = load("selected_application_prefix", (root / PREFIX).with_name("check.py"))
    entry, scheduler = parent.stage(root, work, parent.parents(root, verus))
    expect(sha(entry) == records[PREFIX]["staged_entries_sha256"]["joint"], "wrong joint entry")
    expect(sha(scheduler) == records[PREFIX]["staged_entries_sha256"]["scheduler"], "wrong queue entry")
    pred = entry.parent.parent / "noise-packets/header_deadline_profile.rs"
    expect(sha(pred) == records[PREFIX]["parent_induction"]["strengthened_sha256"], "different verified induction")
    layer = entry.with_name("coupling.rs")
    expect(sha(layer) == records[PREFIX]["inputs_sha256"]["proof/application-prefix-coupling/coupling.rs"],
           "different local application certificate")
    attach_math(entry, layer)
    with entry.open("a") as out:
        for name, dest in (("root.rs", "root.rs"), ("application.rs", "mixed_application.rs")):
            shutil.copyfile(HERE / name, entry.with_name(dest))
            out.write(f'\ninclude!("{dest}");\n')
    return entry, parent


def positive(entry, flags):
    p = subprocess.run([*flags, "--no-cheating", entry], cwd=entry.parent, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=400)
    m = re.search(r"^verification results:: (\d+) verified, 0 errors$", p.stdout, re.M)
    expect(p.returncode == 0 and m and "partial verification" not in p.stdout, p.stdout)
    return int(m[1])


def negatives(entry, flags, controls):
    result = {}
    for mod, _, fn, filename, label, old, new in controls:
        path = entry.with_name(filename)
        if mod.startswith("application_prefix::"):
            path = entry.parent / "application_prefix" / filename
        source = path.read_text()
        expect(source.count(old) == 1, "ambiguous mutation " + label)
        path.write_text(source.replace(old, new))
        try:
            p = subprocess.run([*flags, "--verify-only-module", mod, "--verify-function", "*" + fn, entry],
                               cwd=entry.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               text=True, timeout=380)
        finally:
            path.write_text(source)
        detail = re.search(r"^error: (assertion failed|(?:postcondition|precondition|requires) not satisfied)",
                           p.stdout, re.M)
        expect(p.returncode and detail and filename + ":" in p.stdout and
               re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", p.stdout) and
               not re.search(r"error\[E|timeout|timed out|resource limit|internal error", p.stdout, re.I),
               f"{label}: {p.stdout}")
        result[label] = {"theorem": mod + "::" + fn, "diagnostic": detail[1]}
    return result


def finish(root, work, verus, counts):
    records = parents(root, verus)
    expect(counts == records[PREFIX]["strict_addressed_prerequisites"], "different addressed prerequisites")
    entry, parent = stage(root, work, records, verus)
    flags, _ = parent.flags(root, work, verus)
    n = positive(entry, flags)
    certificate = light_stage(root, work, records)
    plain = [verus, "--crate-type", "lib", "--crate-name", "mixed_certificate", "--num-threads", "1",
             "--triggers-mode", "silent", "--rlimit", "60"]
    leaf_count = positive(certificate, plain)
    rejected = negatives(certificate, plain, CONTROLS[:-1])
    rejected.update(negatives(entry, flags, CONTROLS[-1:]))
    from fixtures import fixtures
    examples = fixtures(root, records[FINAL])
    sources = ("README.md", "check.py", "fixtures.py", "reservation.rs", "rounding.rs", "root.rs", "application.rs")
    return {"schema": "branching-prefix-reservation-v1", "source_revision": BASE,
            "parents_sha256": PINS, "tools_sha256": records[PREFIX]["tools_sha256"],
            "inputs_sha256": {"proof/branching-prefix-reservation/" + src: sha(HERE / src) for src in sources},
            "staged_entry_sha256": sha(entry), "staged_certificate_sha256": sha(entry.with_name("coupling.rs")),
            "selected_client_sha256": records[FINAL]["selected_client_sha256"],
            "comparison_arms_sha256": records[FINAL]["comparison_arms_sha256"],
            "strict_joint_application": n, "strict_finite_certificate": leaf_count, "strict_addressed_prerequisites": counts, "semantic_controls": rejected,
            "profiles": examples, "theorem": "branching_application::complete",
            "scope": {"prefix_certificate": "prefix_application::cert", "prefix_residual": "prefix_application::lost",
                      "whole_subtree_refinement": "F*m=b*L", "always_sufficient_positive_factor": "L",
                      "full_root_factor": 1, "requires_matching_next_laws_on_live_prefixes": True,
                      "matched_root_stopped_cost": 0, "arbitrary_unequal_kernel_zero_cost": False,
                      "rounding_shortfall_numerator_per_listed_edge_at_most": "L*R-1",
                      "application_cost": ["left header/callback", "one middle epsilon", "right header/callback"],
                      "fixed_public_seed": True, "measured_deployment_weights": False, "production_probability": None}}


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
    parent = load("frozen_prefix_inputs", (root / PREFIX).with_name("check.py"))
    joint, _ = parent.imports(root)
    with tempfile.TemporaryDirectory(prefix="branching-prefix-") as td:
        work = Path(td)
        report = finish(root, work, verus, joint.dependencies(work, verus))
    out = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    if args.check:
        expect(out == (HERE / "evidence.json").read_bytes(), "changed branching-prefix receipt")
        print("Verified " + hashlib.sha256(out).hexdigest())
    else:
        sys.stdout.buffer.write(out)


if __name__ == "__main__":
    main()
