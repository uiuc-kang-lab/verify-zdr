#!/usr/bin/env python3
"""Replay the completed I/O comparison for the service and the V2 honest continuation."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from stage_retained_wire import HERE, epoch, once, stage
from check_interleaved import source_tree

base = epoch.base
ROOT = base.ROOT
RECEIPT = epoch.HERE / "dummy-epoch-evidence.json"
PARENT = "dec4f8613445141cad3ff64ee0e63c622391efec8e29fafbd25e9f7406dd461e"
FIXTURE = HERE / "retained_wire_vectors.rs"
EXPECTED = "75 schedules, 824 completed I/O calls, 4773ad99e48e66c1bbf42fd964ab9c2738c7e92d5f61f427b4b4db33ff13a361"
PORT = "effects::measured_prelude::retained_wire"
CONTROLS = {
    "stop_after_response_flush": ("effects","instruction","Call::Flush(true)=>Some(Query::Read(4))","Call::Flush(true)=>None"),
    "condition_backend_on_future": ("effects","common_prefix","host(ops.take(i),query(ops[i]))","host(ops,query(ops[i]))"),
    "skip_receipt_read": (PORT,"finish","let read=read_frame(io,&mut receipt,32);","let read:Result<usize,Error>=Ok(32);"),
    "digest_empty_message": (PORT,"finish","let digest=P::sha256(ct);","let digest=P::sha256(&[]);"),
    "filter_negotiated_length_at_header": (PORT,"exchange","read_frame(io,&mut wire,61440+26)","read_frame(io,&mut wire,q as usize+25)"),
    "release_before_canonical_check": (PORT,"exchange","if !policy::same_bytes(&private,&expected)","if false"),
    "forget_transferred_output": ("effects","same_confirmation","Call::Write(_,v,ok)=>Feedback::Write(v,ok)","Call::Write(_,v,ok)=>Feedback::Write(Seq::empty(),ok)"),
}


def verify_mutations(flags, work, path):
    original = path.read_text()
    failures = {}
    for label,(module,function,before,after) in CONTROLS.items():
        start = original.index("pub(crate) mod retained_wire") if module == PORT else 0
        text = original[:start] + once(original[start:], before, after)
        path.write_text(text)
        status, log = base.checked([*flags, "--verify-only-module", module, "--verify-function", function,
                                    work/"src/lib.rs"], work)
        failure = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", log, re.M)
        if (not status or not failure or not re.search(r"src/effects\.rs:\d+:\d+",log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"error\[E|timed? ?out|rlimit|resource limit|internal error",log,re.I)):
            raise ValueError(f"missing semantic rejection for {label}\n{log[-1600:]}")
        failures[label] = failure[1]
    path.write_text(original)
    return failures


def command(args, work, env=None):
    result = subprocess.run(args, cwd=work, env=env, text=True, capture_output=True, timeout=600)
    if result.returncode:
        raise ValueError(f"{Path(args[0]).name} failed\n{result.stderr[-2400:]}")
    return result.stdout


def expanded_body(text, anchor):
    if text.count(anchor) != 1:
        raise ValueError("ambiguous expanded Rust function " + anchor)
    start = text.index("{", text.index(anchor))
    depth = 0
    for token in re.finditer(r'"(?:[^"\\]|\\.)*"|[{}]', text[start:]):
        if token[0] == "{":
            depth += 1
        elif token[0] == "}":
            depth -= 1
            if depth == 0:
                return text[start:start+token.end()]
    raise ValueError("incomplete expanded Rust function " + anchor)


def tokens(text):
    return " ".join(re.findall(r'"(?:[^"\\]|\\.)*"|\w+|[^\s\w]', text))


def normalized_body(code):
    # Erased assertions yield empty blocks. The two named read results are
    # single-use move bindings immediately matched by the original service.
    code = tokens(code).replace("{ } ;","").replace("{ }","")
    code = re.sub(r" +", " ", code)
    for var,dst,args in [("read","count","io , incoming , 61440 + 26"),("rr","received","io , & mut receipt , 32")]:
        expression = f"read_frame ( {args} )"
        code = code.replace(f"let {var} = {expression} ; let {dst} = match {var}", f"let {dst} = match {expression}")
    code = re.sub(r"= > \{ return (Report \{ [^}]+ \}) ; \} ,?", r"= > return \1 ,", code)
    return tokens(code)


def erased_functions(staged, rustc, tools):
    args = [rustc, "--crate-name","confined_boundary","--crate-type","lib","--edition=2021",
            "-L",f"dependency={tools}","--extern",f"vstd={tools}/libvstd.rlib","-Zunpretty=expanded"]
    stock, augmented = [command([*args,path/"lib.rs"],staged,os.environ | {"RUSTC_BOOTSTRAP":"1"})
                        for path in [base.BOUNDARY,staged/"src"]]
    anchors = {"read_frame":"pub fn read_frame<I: Io>", "write_frame":"pub fn write_frame<I: Io>",
               "finish_initiator":"pub fn finish_initiator<P: Primitives>", "finish_responder":"pub fn finish_responder<P: Primitives>",
               "finish_server":"pub fn finish_server<H: Crypto>", "emit":"fn emit<I: Io,", "serve":"pub fn serve<I: Io, P: server::Primitives,"}
    results = {}
    for name,anchor in anchors.items():
        a,b = [normalized_body(expanded_body(text,anchor)) for text in (stock,augmented)]
        if a != b:
            raise ValueError("changed executable service body " + name)
        if name == "serve":
            projection = normalized_body(expanded_body(augmented, anchor.replace("serve<","serve_projected<")))
            if projection != a:
                raise ValueError("different executable service in the I/O projection")
        results[name] = hashlib.sha256(a.encode()).hexdigest()
    return results


def compile_vectors(work, candidate):
    staged = work / "boundary"
    epoch.package(work,staged)
    manifest = work / "Cargo.toml"
    manifest.write_text(once(manifest.read_text(),str(epoch.VECTORS),str(FIXTURE))
                        + '\n[features]\ncandidate=["confined-boundary/wire-fixture"]\n')
    manifest = staged / "Cargo.toml"
    manifest.write_text(once(manifest.read_text(),"[features]","[features]\nwire-fixture=[]"))
    if candidate:
        # A test-only facade lets this paired fixture act as trusted session owner.
        with (staged / "src/lib.rs").open("a") as lib:
            lib.write('\n#[cfg(feature="wire-fixture")]\npub use effects::measured_prelude::retained_wire::{run as retained_session,Release as LengthRelease};\n')
    flags = ["cargo","build","--offline","--release","--target-dir",work/"target","--bin","measured-handshake-vectors"]
    if candidate:
        flags.extend(["--features","candidate"])
    command(flags,work)
    registry = epoch.registry(work/"Cargo.lock")
    if not registry or not registry <= epoch.registry(ROOT/"tee/Cargo.lock"):
        raise ValueError("dependency outside the selected service lock")
    output = command([work/"target/release/measured-handshake-vectors"],work).strip()
    if output != EXPECTED:
        raise ValueError("unexpected completed call comparison " + output)
    if candidate:
        check = work/"src/bin/public.rs"
        check.parent.mkdir(parents=True)
        check.write_text("use confined_boundary::effects::measured_prelude::retained_wire::run;\nfn main() {}\n")
        status,log = base.checked(["cargo","check","--offline","--locked","--release","--target-dir",work/"target","--bin","public"],work)
        if not status or "error[E0603]: module `retained_wire` is private" not in log:
            raise ValueError("public caller could reach the protected continuation\n"+log[-1200:])
    return {"observations":output,"registry_packages":len(registry)}


def verify(work):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(command(["rustup","which","rustc"],work).strip()).resolve()
    if base.sha(RECEIPT) != PARENT:
        raise ValueError("different measured epoch predecessor")
    predecessor = json.loads(RECEIPT.read_bytes())
    prefix = json.loads(epoch.PRELUDE.read_bytes())
    for rel in [epoch.TEMPLATE,epoch.DUMMY,epoch.PRELUDE,Path(epoch.__file__),base.BOUNDARY/"effects.rs",
                base.BOUNDARY/"stream.rs",base.BOUNDARY/"noise_nk.rs",epoch.PACKETS/"check_dummy_game.py"]:
        if base.sha(rel) != predecessor["inputs_sha256"][str(rel.relative_to(ROOT))]:
            raise ValueError("different handoff input "+str(rel))
    if base.sha(Path(epoch.prelude.__file__)) != prefix["source_sha256"]["check_prelude.py"]:
        raise ValueError("different measured-prefix staging")
    if base.sha(rustc) != prefix["rustc_sha256"] or any(
            base.sha(verus.parent/name) != pin for name,pin in prefix["tools_sha256"].items()):
        raise ValueError("different Rust or Verus toolchain")

    stock, candidate = work/"stock", work/"candidate"
    staged = candidate/"boundary"
    staged.mkdir(parents=True)
    path, digest = stage(staged)
    if digest != predecessor["production_prefix_sha256"]:
        raise ValueError("different production handshake prefix")
    staged_hash = source_tree(staged/"src")
    flags = [verus,"--rlimit","60","--triggers-mode","silent","--num-threads","4","--crate-name","confined_boundary","--crate-type","lib"]
    count = base.strict([*flags,"--no-cheating",staged/"src/lib.rs"],staged)
    erased = erased_functions(staged,rustc,verus.parent)
    controls = verify_mutations(flags,staged,path)
    if staged_hash != source_tree(staged/"src"):
        raise ValueError("mutation changed the positive verification tree")
    shutil.copytree(base.BOUNDARY,stock/"boundary/src")
    original = compile_vectors(stock,False)
    paired = compile_vectors(candidate,True)
    if paired != original:
        raise ValueError("different stock or candidate observation fingerprint")
    inputs = [Path(__file__),HERE/"stage_retained_wire.py",HERE/"check_interleaved.py",FIXTURE,
              HERE/"wire_io.rs.in",HERE/"adaptive_wire.rs.in",HERE/"retained_wire.rs.in",RECEIPT,Path(epoch.prelude.__file__),
              ROOT/"tee/Cargo.lock",ROOT/"tee/boundary/Cargo.toml",ROOT/"tee/vendor/snow/Cargo.toml",ROOT/"tee/vendor/snow/build.rs"]
    return {"strict_verified":count,"semantic_controls":controls,"erased_service_bodies_sha256":erased,
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in inputs},
            "source_trees_sha256":{str(p.relative_to(ROOT)):source_tree(p) for p in
                                  (base.BOUNDARY,ROOT/"tee/src",ROOT/"tee/vendor/snow/src")},
            "staged_boundary_sha256":staged_hash,"production_prefix_sha256":digest,
            "rustc_sha256":prefix["rustc_sha256"],"tools_sha256":prefix["tools_sha256"],
            "paired_software_runs":paired,"candidate_only_refusals":3,"public_import":"E0603",
            "scope":"Completed boundary operations in one honest session. Local fixture with public coins, marker evidence and a test handler. Packet-game setup, causal release, native execution, private delivery and deployment bounds remain open."}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp)),indent=2,sort_keys=True))
