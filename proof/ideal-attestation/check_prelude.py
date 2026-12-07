#!/usr/bin/env python3
"""Check the candidate measured handshake against the production service's exact public prefix."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check as base


TEMPLATE = base.HERE / "prelude.rs.in"
VECTORS = base.HERE / "prelude_vectors.rs"
SOURCE = base.BOUNDARY / "effects.rs"
MARKERS = (
    "    // PRODUCTION CHALLENGE THROUGH OFFER ENCODING\n",
    "    // PRODUCTION OFFER WRITE THROUGH HANDSHAKE WRITE\n",
    "    // PRODUCTION FINAL WRITE RESULT\n",
)


def stage(work):
    shutil.copytree(base.BOUNDARY, work / "src")
    original = SOURCE.read_text()
    service = original.split("pub fn serve<I:Io,P:", 1)[1].split("pub fn connect<I:Io,P:", 1)[0]
    start = "    let mut challenge=[0u8;32];"
    stop = "    let count=match read_frame(io,incoming,61440+26)"
    offer = "    let emitted=emit::<I,ServerTransport<P>>(io,&offer_buffer"
    finish = "    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }\n"
    if any(service.count(s) != 1 for s in (start, stop, offer)):
        raise ValueError("ambiguous production service boundaries")
    body = service[service.index(start):service.index(stop)]
    if body.count(finish) != 2 or not body.endswith(finish):
        raise ValueError("unexpected production write or failure branch")
    split = body.index(offer)
    parts = (body[:split], body[split:-len(finish)], finish)
    if "".join(parts) != body:
        raise ValueError("public prefix is incomplete")
    candidate = TEMPLATE.read_text()
    for marker, source in zip(MARKERS, parts, strict=True):
        if candidate.count(marker) != 1:
            raise ValueError("missing production insertion " + marker)
        candidate = candidate.replace(marker, source)
    source_path = work / "src/effects.rs"
    source_path.write_text(original + "\n" + candidate)
    return original, candidate, hashlib.sha256(body.encode()).hexdigest()


def compiled(work, rustc, verus):
    # Build the same sources with normal Rust macro erasure for the outside
    # caller. The Verus verification build also retains proof-only trait items.
    library = [rustc, "--edition=2021", "--crate-name", "confined_boundary", "--crate-type", "lib",
               "-L", f"dependency={verus.parent}", "--extern", f"vstd={verus.parent}/libvstd.rlib",
               "--out-dir", work, work/"src/lib.rs"]
    build = subprocess.run(library, cwd=work, text=True, capture_output=True)
    if build.returncode:
        raise ValueError("could not build the erased boundary library\n" + build.stderr[-1800:])
    args = [rustc, "--edition=2021", "--extern", f"confined_boundary={work}/libconfined_boundary.rlib",
            "-L", f"dependency={work}", "-L", f"dependency={verus.parent}", "-o", work/"vectors"]
    subprocess.run([*args, VECTORS], check=True, cwd=work)
    output = subprocess.check_output([work/"vectors"], text=True, cwd=work).strip()
    count = re.fullmatch(r"(\d+) production and candidate boundary checks passed", output)
    if not count or int(count[1]) != 724:
        raise ValueError("unexpected runtime coverage: " + output)
    # Compile against the verified library as an unrelated caller. Accessing
    # the retained transport and consuming one provisioned epoch twice must fail.
    prefix = "use confined_boundary::{server::Primitives,composition::Transport,effects::{Io,measured_prelude::*}};\n"
    cases = {
        "reuse": ("fn twice<P:Primitives,I:Io>(ep:Epoch<P>,io:&mut I){respond(ep,io);respond(ep,io);}", "E0382"),
        "extract": ("fn raw<T:Transport>(h:Established<T>)->T {h.transport}", "E0616"),
    }
    for name, (body, error) in cases.items():
        code = work/f"{name}.rs"
        code.write_text(prefix + body + "\nfn main() {}\n")
        fail = subprocess.run([*args, code], text=True, capture_output=True, cwd=work)
        if not fail.returncode or f"error[{error}]" not in fail.stderr:
            raise ValueError("unchecked capability boundary " + name)
    return {"runtime_cases": int(count[1]), "compiler_controls": {k:v[1] for k,v in cases.items()}}


def verify(verus, rustc, work):
    prior = base.HERE / "evidence.json"
    for path, expected in json.loads(prior.read_bytes())["repository_inputs"].items():
        if base.sha(base.ROOT/path) != expected:
            raise ValueError("predecessor input changed: " + path)
    original, candidate, body_hash = stage(work)
    flags = [verus, "--crate-name", "confined_boundary", "--crate-type", "lib", "--rlimit", "60",
             "--num-threads", "4", "--triggers-mode", "silent", "--no-cheating"]
    lib = work/"src/lib.rs"
    verified = base.strict([*flags, "--compile", "--out-dir", work, lib], work)
    runtime = compiled(work, rustc, verus)
    controls = (
        ("substitute_challenge", "server::start(primitives,&challenge,deployment", "server::start(primitives,&[7;32],deployment"),
        ("substitute_reply", "io,&second,48,Ghost(Emission::Public", "io,&[0u8;48],48,Ghost(Emission::Public"),
        ("return_after_failed_write",
         "    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }\n    Report{result:Ok(Established",
         "    Report{result:Ok(Established"),
    )
    refused = {}
    for name, before, after in controls:
        if candidate.count(before) != 1:
            raise ValueError("ambiguous control " + name)
        (work/"src/effects.rs").write_text(original + "\n" + candidate.replace(before, after))
        status, log = base.checked([*flags, lib], work)
        diagnostic = re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)", log, re.M)
        locations = [int(x) for x in re.findall(r"effects\.rs:(\d+):", log)]
        if (not status or not diagnostic or not any(n > len(original.splitlines()) for n in locations)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"error\[E|timed? ?out|rlimit|resource limit|internal error", log, re.I)):
            raise ValueError(f"no candidate theorem rejection for {name}\n{log[-1600:]}")
        refused[name] = diagnostic[1]
    return {"production_prefix_sha256": body_hash, "predecessor_sha256": base.sha(prior),
            "source_sha256": {p.name:base.sha(p) for p in (TEMPLATE, VECTORS, Path(__file__), SOURCE)},
            "tools_sha256": {name:base.sha(verus.parent/name) for name in ("verus", "rust_verify", "vstd.vir", "z3", "libvstd.rlib", "libverus_builtin.rlib",
                                                         "libverus_builtin_macros.so", "libverus_state_machines_macros.so")},
            "rustc_sha256": base.sha(rustc), "combined_boundary_verified": verified,
            "semantic_controls": refused, **runtime}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=base.ROOT/".tools/verus/verus-x86-linux/verus")
    parser.add_argument("--rustc", type=Path, help="compiler matching the Verus toolchain")
    args = parser.parse_args()
    rustc = args.rustc or Path(subprocess.check_output(["rustup","which","rustc"], text=True).strip())
    with tempfile.TemporaryDirectory() as tmp:
        result = verify(args.verus.resolve(),rustc.resolve(),Path(tmp))
    print(json.dumps(result,indent=2))
