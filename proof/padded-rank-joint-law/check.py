"""Rebuild the finite rank law, roster, and sampled population from proof source."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
BOUNDARY_CHECK = PROOF / "padded-vm2-interruption-proof/check.py"
ROSTER_BUILD = PROOF / "padded-cutoff-schedule/native.py"
RANK = PROOF / "padded-rank-entropy"
FACTOR = PROOF / "padded-roster-sampler"
SAMPLER = PROOF / "padded-trial-sampler"
POPULATION = PROOF / "padded-joint-schedule"
JOINT = PROOF / "ideal-attestation/joint_game.rs"
LINUX = PROOF / "client-entropy/sampling.rs"
SOURCES = (SAMPLER / "sampler.rs", SAMPLER / "wide.rs", LINUX, RANK / "rank.rs", FACTOR / "factor.rs",
           POPULATION / "population.rs", POPULATION / "application.rs", JOINT,
           JOINT.with_name("joint_environment.rs"), JOINT.with_name("joint_routing.rs"),
           ROOT / "tee/boundary/src/finite_oracle.rs")

MUTATIONS = [
    ("drop_retries_after_first_rejection", "retry_law",
     "else {first(b,tape.skip(1))}", "else {None}"),
    ("reuse_context_rank_for_ticket_coordinate", "worker",
     "|k:nat|f(factor::select_ticket(p,c,k).unwrap()),0),0)",
     "|k:nat|f(factor::select_ticket(p,c,c).unwrap()),0),0)"),
    ("discard_future_tapes_after_worker_failure", "denominator",
     "failed(prev,plan)*volume(q)+product", "failed(prev,plan)+product"),
    ("drop_unused_suffix_multiplicity", "retry_law",
     "{power(s,(k-1) as nat)+(s-b) as nat*copies", "{1nat+(s-b) as nat*copies"),
]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def excerpt(source, start, end):
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError(f"source markers changed: {start}, {end}")
    return source[source.index(start):source.index(end)]


def stage(work):
    # These are the generic sampler bodies used by rank.rs. The other
    # specializations concern full interactive application schedules.
    src = (SAMPLER / "sampler.rs").read_text()
    generic = (excerpt(src, "pub open spec fn mass", "pub open spec fn trials")
               + excerpt(src, "pub open spec fn refusals", "pub proof fn application")
               + excerpt(src, "pub open spec fn extend", "proof fn add_test"))
    (work / "sampler.rs").write_text("use vstd::prelude::*; use crate::{application as a,joint as g};"
                                     "use g::shared_bit as b; verus! {\n" + generic + "}\n")
    # Take the whole product, integration and image definitions and proofs.
    original = (POPULATION / "population.rs").read_text()
    population = excerpt(original, "pub open spec fn branch", "pub struct External")
    (work / "population.rs").write_text("use vstd::prelude::*; use roster::{finite,probability::Population,"
                                        "product::rows as r,workers as w}; use crate::{application as a,joint as g};"
                                        "use g::shared_bit as b; verus! {\n" + population + "}\n")
    law, = (line for line in (POPULATION / "application.rs").read_text().splitlines()
            if line.startswith("pub type Law<X>"))
    lib = work / "lib.rs"
    lib.write_text("pub use confined_boundary::{challenge_sampling,noise_encoding};\n"
                   f"#[path={json.dumps(str(JOINT))}] pub mod joint;\n"
                   "pub mod application { use vstd::prelude::*; verus! {" + law + "}}\n"
                   "pub mod population; pub mod sampler; pub mod wide; pub mod linux; pub mod rank; "
                   "pub mod factor; pub mod joint_law;\n")
    for source, target in [(LINUX, "linux.rs"), (RANK / "rank.rs", "rank.rs"), (SAMPLER / "wide.rs", "wide.rs"),
                           (FACTOR / "factor.rs", "factor.rs"), (HERE / "law.rs", "joint_law.rs")]:
        shutil.copyfile(source, work / target)
    return lib


def flags(verus, boundary, roster):
    imports = load("native_roster_imports", ROSTER_BUILD).import_flags(roster, boundary)
    return [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--rlimit", "40",
            "--triggers-mode", "silent", *imports]


def controls(driver, args, work, lib):
    mutated = work / "joint_law.rs"
    original = mutated.read_text()
    results = []
    for label, target, before, after in MUTATIONS:
        if original.count(before) != 1:
            raise ValueError(f"mutation anchor changed: {label}")
        mutated.write_text(original.replace(before, after))
        try:
            code, output = driver.run([*args, "--verify-only-module", "joint_law",
                                       "--verify-function", target, lib], work)
        finally:
            mutated.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output, re.M)
        if (code != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
            raise ValueError(label + "\n" + output[-6000:])
        results.append({"change": label, "target": target, "error": error[1]})
    return results


def tools_identity(verus):
    directory = Path(os.environ.get("ZDR_VERUS_TOOLS", verus.parent))
    version = json.loads((directory / "version.json").read_bytes())["verus"]
    if version["commit"] != "1ce6a59bd72713cf486a7660097fe5ac57519617":
        raise ValueError("unexpected Verus commit")
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    rust_version = subprocess.check_output([rustc, "-Vv"], text=True)
    if "release: 1.100.0" not in rust_version.splitlines():
        raise ValueError(rust_version)
    paths = [directory / name for name in ("verus", "rust_verify", "z3", "vstd.vir", "libvstd.rlib",
                                             "libverus_builtin.rlib", "version.json")]
    for name in ("libverus_builtin_macros", "libverus_state_machines_macros"):
        path, = directory.glob(name + ".*")
        paths.append(path)
    hashes = {path.name: sha(path) for path in paths}
    # These Linux receipts identify the reviewed release and compiler on both
    # architectures. On macOS, authenticate the tool files using bootstrap's archive.
    if version["platform"]["os"] == "linux":
        receipt = (BOUNDARY_CHECK.with_name("evidence.json") if version["platform"]["arch"] == "aarch64"
                   else PROOF / "padded-packet-submission/evidence.json")
        data = json.loads(receipt.read_bytes())
        if sha(rustc) != data["rustc_sha256"] or any(hashes.get(name) != pin for name, pin in data["tools_sha256"].items()):
            raise ValueError("verifier or Rust compiler differs from the qualified release")
    else:
        archive = directory.parent / "release.zip"
        bootstrap = (ROOT / "scripts/bootstrap.sh").read_text()
        if sha(archive) not in re.findall(r"^\s*verus_sha=([0-9a-f]{64})$", bootstrap, re.M):
            raise ValueError("unrecognized bootstrap release archive")
        with ZipFile(archive) as files:
            for name, pin in hashes.items():
                if hashlib.sha256(files.read(f"{directory.name}/{name}")).hexdigest() != pin:
                    raise ValueError(f"release member differs: {name}")
    if version["version"] not in subprocess.check_output([verus, "--version"], text=True):
        raise ValueError("invoked verifier differs from selected release")
    return {"version": version["version"], "platform": version["platform"], "tools_sha256": hashes,
            "rustc_sha256": sha(rustc)}


def qualify(work, interim, verus, driver):
    identity = tools_identity(verus)
    paths = set(SOURCES) | set((ROOT / "tee/boundary/src").rglob("*.rs"))
    paths.update([Path(__file__).resolve(), BOUNDARY_CHECK,
                  ROOT / "scripts/bootstrap.sh", BOUNDARY_CHECK.with_name("evidence.json"),
                  PROOF / "padded-packet-submission/evidence.json"])
    # Authenticate each staged parent source against its existing formal receipt.
    previous = {}
    for parent in (RANK, FACTOR):
        receipt = parent / "evidence.json"
        paths.add(receipt)
        previous.update(json.loads(receipt.read_bytes())["inputs_sha256"])
    for path in SOURCES:
        if previous.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"source differs from predecessor evidence: {path}")
    pins = {str(path.relative_to(ROOT)): sha(path) for path in paths}
    boundary, boundary_count = driver.boundary(interim, verus)
    pins[str(ROSTER_BUILD.relative_to(ROOT))] = sha(ROSTER_BUILD)
    roster, closure = load("native_roster", ROSTER_BUILD).exports(interim, boundary, verus)
    pins.update(closure["inputs_sha256"])
    article = HERE / "law.rs"
    pins[str(article.relative_to(ROOT))] = sha(article)
    lib = stage(work)
    verify = flags(verus, boundary, roster)
    count = driver.strict([*verify, "--no-cheating", "--compile", lib], work)
    failures = controls(driver, verify, work, lib)
    if any(sha(ROOT / path) != pin for path, pin in pins.items()):
        raise ValueError("proof sources changed during compilation")
    return {"verified": {"boundary": boundary_count, **closure["verified"], "rank_joint_law_crate": count},
            "strict_flags": ["--no-cheating", "--compile"], "semantic_controls": failures,
            "inputs_sha256": pins, "toolchain": identity,
            "staged_roster_sha256": closure["staged_rust_sha256"],
            "fresh_exports_sha256": {**closure["exports_sha256"],
                                     **{name: sha(boundary/name) for name in ("confined_boundary.vir", "libconfined_boundary.rlib")}}}


def check(work, focus=None, function=None):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    driver = load("verified_boundary", BOUNDARY_CHECK)
    if focus:
        boundary, roster = [p.resolve() for p in focus]
        lib = stage(work)
        args = [*flags(verus, boundary, roster), "--verify-only-module", "joint_law"]
        if function:
            args.extend(["--verify-function", function])
        code, output = driver.run([*args, lib], work)
        count = re.search(r"^verification results:: ([1-9]\d*) verified, 0 errors\b", output, re.M)
        if code or not count:
            raise ValueError(output[-10000:])
        return {"focused_verified": int(count[1])}
    with tempfile.TemporaryDirectory(dir=work) as interim:
        return qualify(work, Path(interim), verus, driver)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", type=Path, nargs=2, metavar=("BOUNDARY", "ROSTER"),
                        help="quick local check using existing native exports")
    parser.add_argument("--function", help="select one function in --focus mode")
    args = parser.parse_args()
    if args.function and not args.focus:
        parser.error("--function requires --focus")
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(check(Path(scratch), args.focus, args.function), sort_keys=True, indent=2))
