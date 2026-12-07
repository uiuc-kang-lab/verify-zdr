#!/usr/bin/env python3
"""Verify a public prediction of ciphertext provenance made before each game receive."""

import argparse
import json
import os
from pathlib import Path
import re
import tempfile

import check_resident_admission as resident
from check_executable_observer import capture, sha, strict

HERE, ROOT = resident.HERE, resident.ROOT
ARTICLE = HERE / "public_origin.rs"
BASE = HERE / "resident_admission_evidence.json"


def stage(work):
    prior = json.loads(BASE.read_bytes())
    for name, digest in prior["inputs_sha256"].items():
        if sha(ROOT / name) != digest:
            raise ValueError("changed source prerequisite: " + name)
    b, scheduler = resident.stage(work)
    for path, digest in prior["compiled_sources"].items():
        if sha(b.parent / path) != digest:
            raise ValueError("different boundary: " + path)
    for name, digest in prior["scheduler_sources"].items():
        if sha(scheduler.with_name(name)) != digest:
            raise ValueError("different scheduler: " + name)
    extend(scheduler)
    return b, scheduler


def extend(scheduler):
    h = scheduler.with_name("flight_history.rs")
    src = h.read_text()
    hook = """        let ghost snapshot=self.public_records@;
        let ghost operand=input;
        let verdict=before_receive(&self.public_records,call,&input);
        let output = self.game.apply(call, input);
        let entry=PublicRecord { emission:send_result(call,&output),verdict };
        proof {
            let next=self.applications();
            assert(next==prior.push((call,operand,output)));
            assert(prior.is_prefix_of(next));
            let seen=snapshot.map(|_:int,v:PublicRecord| emitted(&v));
            assert(seen =~= public_sends(next).take(prior.len() as int)) by {
                assert forall|i:int| 0<=i<prior.len() implies #[trigger] seen[i]==public_sends(next)[i] by {
                    assert(next[i]==prior[i]);
                }
            }
            assert(verdict==at_receive(next,prior.len() as int));
            append_public(snapshot,prior,next,entry);
        }
        self.public_records.push(entry);"""
    for old, new in [
        ("    public_firsts:Vec<(Call,FirstFlight)>,", "    public_records:Vec<PublicRecord>,\n    public_firsts:Vec<(Call,FirstFlight)>,"),
        ("        &&& self.public_firsts@==self.outputs()", "        &&& consistent(self.public_records@,self.applications())\n        &&& self.public_firsts@==self.outputs()"),
        ("public_firsts:Vec::new(),", "public_records:Vec::new(),public_firsts:Vec::new(),"),
        ("        let output = self.game.apply(call, input);", hook),
    ]:
        src = resident.once(src, old, new)
    h.write_text(src + "\n" + ARTICLE.read_text())
    for path, typename, child, scheduler_root in [
        (scheduler.with_name("first_read_pool.rs"), "ReadPool<G,P>", "history", False),
        (scheduler.with_name("flight_sessions.rs"), "Sessions<G,P>", "readers", False),
        (scheduler, "Scheduler<G,P,H>", "sessions", True),
    ]:
        mod = "first::flight_history" if scheduler_root else "flight_stream::flight_history"
        types = "G:TrafficOracle,P:PublicProjection,H:Digest" if scheduler_root else "G:HandshakeOracle,P:PublicProjection"
        clause = " where G::Reply:SecondReply" if scheduler_root else ""
        with path.open("a") as stream:
            stream.write(f"""
verus! {{
impl<{types}> {typename}{clause} {{
    pub fn observed_origin(&self,i:usize)->(out:Option<{mod}::Origin>)
        requires self.valid(),
        ensures out==if i<self.applications().len() {{{mod}::at_receive(self.applications(),i as int)}} else {{None}},
    {{self.{child}.observed_origin(i)}}
}}
}}
""")


def runtime(work, verus, boundary, scheduler):
    import shutil
    from check_flight_history import dependencies

    dst = work / "erased"
    dst.mkdir()
    lookup = ["-L", f"dependency={verus.parent}", "-L", f"dependency={dst}"]

    def library(name, source, extra=()):
        capture(["rustc", "--edition=2021", "--crate-name", name, "--crate-type", "rlib",
                 "--out-dir", dst, *lookup, "--extern", f"vstd={verus.parent}/libvstd.rlib",
                 *extra, source], dst)
        return ["--extern", f"{name}={dst}/lib{name}.rlib"]

    outer = library("confined_boundary", boundary)
    driver = library("application_scheduler", scheduler, outer)
    dummy = library("length_dummy", HERE / "length_dummy.rs", outer)
    for name in ("memory", "noise"):
        shutil.copyfile(ROOT / f"tee/src/{name}.rs", dst / f"{name}.rs")
    snow = (HERE / "snow_traffic.rs").read_text().replace("fn seed(role:", "pub(crate) fn seed(role:")
    snow = snow.replace("let prologue = u64::try_from(call.context).unwrap().to_be_bytes();",
                        "let prologue = digest(&u64::try_from(call.context).unwrap().to_be_bytes());")
    (dst / "snow_traffic.rs").write_text(snow)
    if sha(dst / "snow_traffic.rs") != json.loads(BASE.read_bytes())["erased_vectors"]["game_harness_sha256"]:
        raise ValueError("different independent Snow harness")
    bootstrap = (HERE / "resident_admission_vectors.rs").read_text().split("fn transfer(wire:", 1)[0]
    fixture = (HERE / "real_record_oracle_vectors.rs").read_text()
    helpers = fixture[fixture.index("fn send_frame("):fixture.index("fn trial(")]
    (dst / "main.rs").write_text(bootstrap + helpers + (HERE / "public_origin_vectors.rs").read_text())
    (dst / "Cargo.toml").write_text(f"""
[package]
name = "public-origin"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "public-origin"
path = "main.rs"
[dependencies]
curve25519-dalek = {{ version = "=4.1.3", default-features = false }}
sha2 = "=0.10.9"
zeroize = "=1.8.2"
snow = {{ path = {json.dumps(str(ROOT / 'tee/vendor/snow'))}, default-features = false, features = ["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2","use-getrandom"] }}
""")
    lock = ROOT / "tee/Cargo.lock"
    shutil.copyfile(lock, dst / "Cargo.lock")
    capture(["cargo", "metadata", "--offline", "--format-version=1"], dst)
    packages = dependencies(dst / "Cargo.lock")
    if not packages or not packages <= dependencies(lock):
        raise ValueError("unqualified runtime dependencies")
    capture(["cargo", "rustc", "--quiet", "--locked", "--offline", "--release", "--bin", "public-origin",
             "--", *lookup, *outer, *dummy, *driver], dst)
    _, result = capture([dst / "target/release/public-origin"], dst)
    if result.splitlines() != ["Intact", "CrossRequest", "AlterRequest", "CrossResponse", "AlterResponse"]:
        raise ValueError("incomplete live schedules: " + result)
    return {"two_peer_schedules": result.splitlines(), "registry_packages": len(packages)}


CONTROLS = {
    "accept_different_wire_bytes": ("predicts", "&& confined_boundary::policy::same_bytes(&s.bytes,wire)", ""),
    "ignore_sender_context": ("predicts", "opposite && s.call.context==receiver.context &&", "opposite &&"),
    "choose_latest_duplicate": ("predicts", "Origin::Missing=>Origin::Unique(i),_=>Origin::Ambiguous",
                                "Origin::Missing=>Origin::Unique(i),_=>Origin::Unique(i)"),
    "use_entire_completed_tape": ("prefix_stable", "scan(public_sends(rows).take(i),c,wire)", "scan(public_sends(rows),c,wire)"),
    "charge_ambiguous_as_unique_origin": ("authenticated_origin", "at_receive(rows,i)==Some(Origin::Unique(j as usize)) ||",
                                          "at_receive(rows,i)==Some(Origin::Unique(j as usize)) &&"),
}


def verify(work, verus):
    prior = json.loads(BASE.read_bytes())
    if any(sha(verus.parent / n) != h for n,h in prior["tools_sha256"].items()):
        raise ValueError("different proof toolchain")
    b, s = stage(work)
    flags = [verus, "--crate-type", "lib", "--num-threads", "4", "--out-dir", work, "--triggers-mode", "silent"]
    nb = strict([*flags, "--crate-name", "confined_boundary", "--no-cheating", "--compile", "--export",
                 work / "boundary.vir", b], work)
    verify_flags = [*flags, "--crate-name", "origin_scheduler", "--import", f"confined_boundary={work}/boundary.vir",
                    "--extern", f"confined_boundary={work}/libconfined_boundary.rlib"]
    count = strict([*verify_flags, "--no-cheating", s], work)
    erased = runtime(work, verus, b, s)
    history = s.with_name("flight_history.rs")
    source = history.read_text()
    errors = {}
    for name, (function, old, new) in CONTROLS.items():
        history.write_text(resident.once(source, old, new))
        try:
            rc, log = capture([*verify_flags, "--verify-only-module", "flight_sessions::first_read_pool::flight_stream::flight_history",
                               "--verify-function", function, s], work, ok=False)
        finally:
            history.write_text(source)
        failure = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)$", log, re.M)
        if (not rc or not failure or not re.search(r"flight_history\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
            raise ValueError(name + " did not fail semantically\n" + log)
        errors[name] = {"function": function, "diagnostic": failure[1]}
    inputs = [BASE, ARTICLE, Path(__file__).resolve(), Path(resident.__file__), HERE / "public_origin_vectors.rs",
              HERE / "resident_admission_vectors.rs", HERE / "real_record_oracle_vectors.rs", HERE / "snow_traffic.rs",
              HERE / "length_dummy.rs", HERE / "check_executable_observer.py", HERE / "check_flight_history.py",
              ROOT / "tee/Cargo.lock", ROOT / "tee/src/noise.rs", ROOT / "tee/src/memory.rs"]
    return {"strict_boundary": nb, "strict_scheduler_and_public_filter": count, "erased": erased,
            "semantic_controls": errors, "tools_sha256": prior["tools_sha256"],
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS", ROOT / ".tools/verus/verus-x86-linux/verus"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        evidence = verify(Path(tmp), args.verus.resolve())
    result = json.dumps(evidence, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
