"""Verify gated public reads on the affine request and response held by the endpoint."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
SESSION = PROOF / "padded-simulator-session"
PORT = PROOF / "padded-simulator-port"
OFFER = PROOF / "padded-simulator-offer/check.py"
NATIVE = PROOF / "padded-cutoff-schedule/native.py"
BOUNDARY = PROOF / "padded-vm2-interruption-proof/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
FORWARD = PROOF / "shared-responder-v2/forward.rs"
MODULE = "flights::session::split"
SPLIT = "flights/session/split.rs"
MUTATIONS = [
    ("substitute_empty_endpoint_frame", "activation.rs", "activation", "Buffer::publish",
     "io.write_all(&self.wire) && io.flush()", "io.write_all(&[]) && io.flush()"),
    ("read_without_successful_publication", SPLIT, MODULE, "handoff",
     "if !q.wire.publish(client_wire)", "if q.wire.publish(client_wire)"),
    ("dispatch_extra_prefix_command_for_application_read", SPLIT, MODULE, "dispatch",
     "let out=application(&mut lanes[k.socket],k);",
     "let _=forward::activate(h,Prefix::First{socket:k.socket,offset:k.offset,budget:k.budget});"
     "let out=application(&mut lanes[k.socket],k);"),
    ("accept_stale_read_offset", "wire_port.rs", "wire_port", "app",
     " || !b.at(k.offset)", ""),
]


def wire_port():
    source = (PORT / "port.rs").read_text()
    parts = []
    for start, stop in [
        ("#[derive(Clone,Copy,PartialEq,Eq)]", "pub open spec fn offer"),
        ("pub open spec fn part", "pub open spec fn query"),
        ("pub open spec fn slice", "pub fn flight"),
        ("pub fn app(", "pub fn issue"),
    ]:
        if source.count(start) != 1 or source.count(stop) != 1:
            raise ValueError(f"port source boundaries changed: {start}, {stop}")
        parts.append(source[source.index(start):source.index(stop)])
    # Forward cursor facts already ensured by the original Buffer::read. Keep
    # the executable port body byte-identical to the original selected adapter.
    check = "&&& final(b).valid() && final(b).wire()==old(b).wire()"
    if parts[-1].count(check) != 1:
        raise ValueError("port read contract changed")
    parts[-1] = parts[-1].replace(check, check + """
        &&& final(b).owner()==old(b).owner() && final(b).phase()==old(b).phase()
        &&& hit ==> final(b).offset()==(if old(b).wire().len()-k.offset<k.budget {
            old(b).wire().len() as int
        } else {k.offset+k.budget})""")
    return ("use vstd::prelude::*; use crate::activation::Buffer; use roster::routing as r;\n"
            "verus! {\n" + "".join(parts) + "\n}\n")


def stage(work):
    src = work / "src"
    src.mkdir()
    paths = runpy.run_path(str(OFFER))["stage_provider"](src)
    # Use the same nominal types as flights::session. Its private wire field
    # then denotes the buffer produced by the actual retained channel.
    modules = ["provider", "preimage", "server"]
    for folder, names in [
        (ROOT / "tee/boundary/src", ("client", "nitro_client")),
        (PROOF / "padded-simulator-flights", ("flights", "operands")),
        (PROOF / "padded-simulator-traffic", ("generator", "slots")),
        (PROOF / "padded-delivery-receipt", ("receipt",)),
        (PROOF / "padded-channel-operations", ("operations",)),
        (PROOF / "padded-simulator-activation", ("activation",)),
    ]:
        for name in names:
            source = folder / (name + ".rs")
            shutil.copyfile(source, src / source.name)
            paths.append(source)
            modules.append(name)
    codec = PROOF / "padded-record/codec.rs"
    (work / "padded-record").mkdir()
    shutil.copyfile(codec, work / "padded-record" / codec.name)
    for name, addition in [
        ("client", PROOF / "issued-responder-flight/accepted.rs"),
        ("server", PROOF / "padded-simulator-flights/valid.rs"),
        ("client", SESSION / "client.in"),
        ("activation", SESSION / "buffer.in"),
        ("activation", PORT / "accessor.rs"),
        ("activation", HERE / "buffer.rs"),
    ]:
        with (src / (name + ".rs")).open("a") as target:
            target.write(addition.read_text())
        paths.append(addition)
    flight = src / "flights"
    article = flight / "session"
    article.mkdir(parents=True)
    with (src / "flights.rs").open("a") as target:
        target.write("\npub mod session;\n")
    (flight / "session.rs").write_text((SESSION / "session.rs").read_text() + "\npub mod split;\n")
    shutil.copyfile(HERE / "split.rs", article / "split.rs")
    shutil.copyfile(FORWARD, src / "forward.rs")
    (src / "wire_port.rs").write_text(wire_port())
    lib = src / "lib.rs"
    lib.write_text("extern crate alloc; pub use confined_boundary::{attestation_acceptance,offer,policy,"
                   "same_digest,handshake,composition,records};\n" +
                   "".join(f"pub mod {module};\n" for module in [*modules, "forward", "wire_port"]))
    return lib, [*paths, codec, SESSION / "session.rs", FORWARD, PORT / "port.rs", OFFER, HERE / "split.rs"]


def controls(driver, flags, lib, work):
    failures = []
    for name, source, module, function, old, new in MUTATIONS:
        path = lib.parent / source
        original = path.read_text()
        if original.count(old) != 1:
            raise ValueError(f"mutation anchor changed: {name}")
        path.write_text(original.replace(old, new))
        try:
            code, output = driver["run"]([*flags, "--verify-only-module", module,
                                         "--verify-function", function, lib], work)
        finally:
            path.write_text(original)
        error = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)", output, re.M)
        if (code != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"^error\[E|resource limit|timed out|internal error", output, re.I | re.M)):
            raise ValueError(name + "\n" + output[-8000:])
        failures.append({"change": name, "target": f"{module}::{function}", "error": error[1]})
    return failures


def check(work, focus, function):
    driver = runpy.run_path(str(BOUNDARY))
    rank = runpy.run_path(str(RANK))
    native = runpy.run_path(str(NATIVE))
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    if focus:
        boundary, roster = [p.resolve() for p in focus]
    else:
        identity = rank["tools_identity"](verus)
        boundary, boundary_count = driver["boundary"](work, verus)
        roster, closure = native["exports"](work, boundary, verus)
    with native["checkout_reads"]() as reads:
        lib, inputs = stage(work)
    flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--rlimit", "40", "--triggers-mode",
             "silent", *native["import_flags"](roster, boundary)]
    if focus:
        flags.extend(["--verify-only-module", MODULE])
        if function:
            flags.extend(["--verify-function", function])
        code, output = driver["run"]([*flags, lib], work)
        count = re.search(r"^verification results:: ([1-9]\d*) verified, 0 errors\b", output, re.M)
        if code or not count:
            raise ValueError(output[-10500:])
        return {"focused_verified": int(count[1])}
    # The imported session and port bodies must match the two archived articles.
    old = {}
    receipts = [SESSION / "evidence.json", PORT / "evidence.json"]
    for receipt in receipts:
        old.update(json.loads(receipt.read_bytes())["inputs_sha256"])
    for source in inputs:
        if source.parent != HERE and old.get(str(source.relative_to(ROOT))) != sha(source):
            raise ValueError(f"parent source changed: {source}")
    paths = set(inputs) | set(receipts) | {p for p in reads if p.is_file()}
    paths.update((ROOT / "tee/boundary/src").rglob("*.rs"))
    paths.update([Path(__file__).resolve(), NATIVE, BOUNDARY, RANK])
    pins = {**closure["inputs_sha256"], **{str(p.relative_to(ROOT)): sha(p) for p in paths}}
    tally = driver["strict"]([*flags, "--no-cheating", "--compile", lib], work)
    failures = controls(driver, flags, lib, work)
    if any(sha(ROOT / path) != pin for path, pin in pins.items()):
        raise ValueError("source changed during verification")
    return {"verified": {"boundary": boundary_count, **closure["verified"], "continuation_crate": tally},
            "strict_flags": ["--no-cheating", "--compile"], "semantic_controls": failures,
            "inputs_sha256": pins, "toolchain": identity, "staged_roster_sha256": closure["staged_rust_sha256"],
            "staged_endpoint_sha256": {str(path.relative_to(lib.parent)): sha(path)
                                       for path in sorted(lib.parent.rglob("*.rs"))},
            "fresh_exports_sha256": {**closure["exports_sha256"], **{n: sha(boundary/n) for n in
                                     ("confined_boundary.vir", "libconfined_boundary.rlib")}}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--focus", type=Path, nargs=2, metavar=("BOUNDARY", "ROSTER"))
    cli.add_argument("--function", help="select one function in --focus mode")
    args = cli.parse_args()
    if args.function and not args.focus:
        cli.error("--function requires --focus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp), args.focus, args.function), sort_keys=True, indent=2))
