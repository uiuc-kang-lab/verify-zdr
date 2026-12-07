"""Replay the candidate connect path with erased labels for its early exits."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOF = HERE.parent
BOUNDARY = ROOT / "tee/boundary/src"
STAGER = PROOF / "padded-approved-session/stage.py"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def once(s, a, b):
    if s.count(a) != 1:
        raise ValueError(a)
    return s.replace(a, b)


def check(exports, work):
    candidate = PROOF / "padded-arm64/evidence.json"
    pins = PROOF / "padded-packet-submission/evidence.json"
    tool = Path(os.environ["ZDR_VERUS"]).resolve()
    cert = json.loads(pins.read_bytes())
    for directory, items in ((ROOT, json.loads(candidate.read_bytes())["inputs_sha256"]),
                             (exports, cert["confined_boundary_exports"]), (tool.parent, cert["tools_sha256"])):
        for path, expected in items.items():
            if sha(directory / path) != expected:
                raise ValueError(path)
    adapter = ROOT / "tee/nitro/src/protocol.rs"
    route = adapter.read_text()
    for line in ("connect_with(stream,policy,nonce,primitives)", "effects::connect(&mut Checked::new(StreamIo(stream)),&mut primitives,expected,&nonce,&mut offer)",
                 ".result.map(ClientSession::from_established).map_err(effect_failed)"):
        if route.count(line) != 1:
            raise ValueError(line)
    spec = importlib.util.spec_from_file_location("endpoint_stage", STAGER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    lib = module.stage(work)
    with lib.open("a") as stream:
        stream.write("pub use confined_boundary::Gate; pub mod connect;\n")
    source = (BOUNDARY / "effects.rs").read_text()
    base = source[:source.index("pub type ServerTransport")]
    connect = source[source.index("pub type ClientTransport"):source.index("pub trait Hash")]
    signature, body = connect.split("    ensures permitted_trace", 1)
    body = body[body.index("\n{"):]
    signature = once(signature, "report:Report<", "decision:Decision<")
    # Only add erased branch labels and proofs to the reached returns. The
    # original reports, conditionals, I/O operands and their ordering are kept.
    pattern = r"Report \{result:(?:Err\((?:Error::Protocol|e)\)|Ok\(c\)),events:Ghost\(events\)\}"
    labels = iter(["Challenge", "OfferRead", "Refused(length)", "Flight(n)", "Flight(n)", "Flight(n)", "Flight(n)"])
    def label(m):
        return "Decision {report:" + m[0] + ",stage:Ghost(Stage::" + next(labels) + ")}"
    body, count = re.subn(pattern, label, body)
    if count != 7:
        raise ValueError("changed connect exits")
    body = once(body, "let ghost encoded=", "let ghost n=length;\n    let ghost encoded=")
    body = once(body, "client::accepted_binding::<P>(expected,encoded,nonce,accepted,first@);",
                """client::accepted_binding::<P>(expected,encoded,nonce,accepted,first@);
        assert(eligible::<P>(expected,nonce,encoded)); necessary::<P>(expected,nonce,encoded);
        assert(encoded =~= offer_buffer@.take(n as int));
        assert(io.received()==old(io).received()+frame(encoded));""")
    body = once(body, "let mut second=[0u8;48];", "let ghost before_second=io.received(); let mut second=[0u8;48];")
    begin=body.index("    let emitted=emit::<I,ClientTransport<P>>(io,&first")
    a,b=body[:begin],body[begin:]
    b=once(b,"    if let Err(e)=emitted.result", """    proof {
        assert(events[1].bytes()==first@);
        assert(prefix(io.received(),io.received())) by {assert(io.received().take(io.received().len() as int) =~= io.received());}
    }
    if let Err(e)=emitted.result""")
    b=once(b,"Err(e)=>return Decision", "Err(e)=>{proof { offer_prefix(before_second,io.received()); } return Decision")
    b=once(b,"Ghost(Stage::Flight(n))} };","Ghost(Stage::Flight(n))} } };")
    b=once(b,"match accepted.finish","proof {offer_prefix(before_second,io.received());} match accepted.finish")
    body=a+b
    path = lib.with_name("connect.rs")
    staged = base + (HERE / "contract.in").read_text() + signature + (HERE / "ensures.in").read_text() + body + "}\n"
    path.write_text(staged)
    flags = [tool, "--extern", f"confined_boundary={exports}/libconfined_boundary.rlib",
             "--import", f"confined_boundary={exports}/confined_boundary.vir", "--crate-type", "rlib",
             "--num-threads", "1", "--triggers-mode", "silent", "--rlimit", "4"]
    def run(options):
        return subprocess.run([*flags, *options, lib], cwd=work, capture_output=True, text=True, timeout=180)
    good = run(["--no-cheating","--compile"])
    verified = re.search(r"verification results:: (\d+) verified, 0 errors", good.stdout)
    if good.returncode or not verified:
        raise ValueError(good.stdout + good.stderr)
    changes = [
        ("approve_different_nonce", "approve(primitives,expected,nonce,", "approve(primitives,expected,&[0;32],"),
        ("record_first_write_on_refusal", "Ghost(Stage::Refused(length))", "Ghost(Stage::Flight(length))"),
        ("approve_only_prefix", "&offer_buffer[..length],&mut first", "&offer_buffer[..0],&mut first"),
    ]
    for name, a, b in changes:
        path.write_text(once(staged,a,b))
        bad = run(["--verify-only-module", "connect", "--verify-function", "connect"])
        if bad.returncode != 1 or not re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)",bad.stderr):
            raise ValueError(name + bad.stdout + bad.stderr)
    paths = [HERE/"check.py", HERE/"contract.in", HERE/"ensures.in", candidate, pins, adapter, STAGER,
             PROOF/"padded-profile-binding/stage.py", *(BOUNDARY / (n+".rs") for n in ("effects","client","offer","preimage","policy","server")),
             *(PROOF / n for n in ("padded-record/codec.rs","padded-channel-operations/operations.rs","padded-delivery-receipt/receipt.rs"))]
    return {"strict_verified":int(verified[1]), "rejected_changes":[x[0] for x in changes],
            "staged_connect_sha256":hashlib.sha256(staged.encode()).hexdigest(),
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in paths}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(directory)), indent=2,sort_keys=True))
