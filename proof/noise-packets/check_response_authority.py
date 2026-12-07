"""Join the selected service's production authorization prefix to its addressed game send."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile

from check_application_scheduler import check_hash, stage_scheduler
from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BOUNDARY = ROOT / "tee/boundary/src"
PREDECESSOR = HERE / "application_scheduler_evidence.json"
COMPOSE = BOUNDARY / "composition.rs"
PREFIX = "    /* PRODUCTION_SERVE_PREFIX */"
SEAL = "    let n = match transport.seal(&response[..length], encrypted) { Ok(n) => n, Err(e) => return Err(e) };"
EXTRA = ("response_authority_frame.rs", "response_authority_lane.rs", "response_authority_cut.rs",
         "response_authority_prefix.rs", "response_authority.rs")


def strengthen(src, method, clause):
    key = " fn " + method
    if src.count(key) != 1:
        raise ValueError("ambiguous method " + method)
    before, rest = src.split(key)
    signature, after = rest.split("ensures ", 1)
    return before + key + signature + "ensures " + clause + ",\n            " + after


def stage(work):
    check_hash(PREDECESSOR, "05fc04f0e21139e895d07590df3e39c8ba0d4743ecd238260939ce62ad710efe")
    predecessor = json.loads(PREDECESSOR.read_bytes())
    for name in ("check_application_scheduler.py", "check_executable_observer.py", "length-dummy-evidence.json"):
        path = HERE / name
        check_hash(path, predecessor["input_sha256"][str(path.relative_to(ROOT))])
    measured = json.loads((HERE / "length-dummy-evidence.json").read_bytes())["source"]["inputs_sha256"]
    sources = {str(p.relative_to(ROOT)) for p in BOUNDARY.rglob("*.rs")}
    if sources != {p for p in measured if p.startswith("tee/boundary/src/") and p.endswith(".rs")}:
        raise ValueError("different production boundary source set")
    for name in sources:
        check_hash(ROOT / name, measured[name])
    root = stage_scheduler(work)
    pins = predecessor["staged_sha256"]
    for name, h in pins.items():
        check_hash(root.with_name(name), h)
    check_hash(COMPOSE,"d1377ecebbe265e9623bfe8606f644cf02936402146533f84d7b3da101e78a4a")
    serve = COMPOSE.read_text().split("pub fn serve<T: Transport, H: Handler>", 1)[1].split("/// Construct and encrypt",1)[0]
    prefix, seal, _ = serve.split("\n{\n", 1)[1].partition(SEAL)
    if not seal or (HERE / EXTRA[3]).read_text().count(PREFIX) != 1:
        raise ValueError("different production seal operand")
    additions = [ (HERE / n).read_text() for n in EXTRA ]
    additions[3] = additions[3].replace(PREFIX, prefix.rstrip("\n"))
    # Carry the encoded port and input agreement from the already verified Sessions contract.
    def coherence(after, before):
        return (f"{after}.applications() != {before}.applications() ==> "
                f"{after}.applications().last().0.channel == {after}.applications().last().1.channel_spec()")
    for file, methods, addition in [
        ("application_frame.rs", {}, additions[0]),
        ("application_lane.rs", {n:coherence("final(sessions)", "old(sessions)") for n in ("received<", "seal<")}, additions[1]),
        (root.name, {"advance(":coherence("final(sessions)", "old(sessions)"), "step(":coherence("final(self)", "old(self)")},
         "\n".join(additions[2:]))]:
        p = root.with_name(file)
        original = p.read_text()
        for method, extra in methods.items():
            original = strengthen(original, method, extra)
        p.write_text(original + "\n" + addition)
    return root


CONTROLS = {
    "copy_length_header_into_request": ("application_frame.rs", "b.extend_from_slice(&self.bytes[4..]);",
        "b.extend_from_slice(&self.bytes[..]);"),
    "skip_authenticated_envelope_validation": ("application_scheduler.rs",
        "if n != request.len() || !records::validate_request(request, maximum_request) {", "if n != request.len() {"),
    "pass_record_header_to_handler": ("application_scheduler.rs", "handler.invoke(&request[9..], &mut response[10..])",
        "handler.invoke(request, &mut response[10..])"),
    "replace_request_id_at_encoding": ("application_scheduler.rs", "encode_response(gate, response, request, completion)",
        "encode_response(gate, response, &[0u8;9], completion)"),
    "permit_external_service_send": ("application_scheduler.rs",
        "if matches!(event,Event::SendRecord(_,_)|Event::SendLength(_)) { return Outcome::Unavailable; }",
        "if matches!(event,Event::SendLength(_)) { return Outcome::Unavailable; }"),
    "release_real_record_in_length_mode": ("application_scheduler.rs", "ReleaseMode::Length => Event::SendLength(length),",
        "ReleaseMode::Length => { let mut leak=Vec::new(); leak.extend_from_slice(&response[..length]); Event::SendRecord(leak,false) },"),
    "seal_on_different_context": ("application_scheduler.rs", "self.inner.step(Side::Server,ctx,event);",
        "self.inner.step(Side::Server,0,event);"),
}


def controls(work, root, flags, verified):
    for label, (name, original, changed) in CONTROLS.items():
        p = root.with_name(name)
        src = p.read_text()
        if src.count(original) != 1:
            raise ValueError("ambiguous mutation " + label)
        pos = src.index(original)
        methods = list(re.finditer(r"^\s*(?:pub(?:\(crate\))? )?fn (\w+)\b", src, re.M))
        method = max((m for m in methods if m.start() < pos), key=lambda m:m.start())
        end = next((m.start() for m in methods if m.start() > pos),len(src))
        lo, hi = src.count("\n",0,method.start()) + 1, src.count("\n",0,end)+1
        p.write_text(src.replace(original,changed))
        try:
            status, log = capture([*flags,root],work,ok=False)
        finally:
            p.write_text(src)
        loc = re.findall(r"^error: (?:postcondition not satisfied|assertion failed|precondition not satisfied)"
                         r"\n\s*--> [^\n]*" + re.escape(name) + r":(\d+):\d+", log, re.M)
        if (not status or not loc or not any(lo <= int(n) < hi for n in loc)
                or not re.search(rf"^verification results:: {verified-1} verified, 1 errors?$",log,re.M)
                or re.search(r"partial verification|timed out|timeout|rlimit|resource limit|error\[E",log,re.I)):
            raise ValueError(f"{label} did not reject {method[1]}'s contract\n{log}")


EXPECTED = "14 addressed service runs, both releases, five completion paths, authentication and envelope rejection"


def execute(work, verus, rustc, boundary_work, boundary_count):
    if boundary_count != 682:
        raise ValueError(f"expected 682 verified production items, got {boundary_count}")
    root = stage(work)
    flags = [verus, "--crate-type", "lib", "--crate-name", "response_authority", "--no-cheating",
             "--triggers-mode", "silent", "--num-threads", "3", "--out-dir", work,
             "--import", f"confined_boundary={boundary_work}/boundary.vir",
             "--extern", f"confined_boundary={boundary_work}/libconfined_boundary.rlib"]
    count = strict([*flags,root],work)
    if count != 178:
        raise ValueError(f"expected 178 verified service and scheduler items, got {count}")
    base_path = HERE / "application_scheduler_vectors.rs"
    check_hash(base_path, json.loads(PREDECESSOR.read_bytes())["input_sha256"][str(base_path.relative_to(ROOT))])
    base_src = base_path.read_text()
    if base_src.count("fn main() {") != 1:
        raise ValueError("different baseline vector entry")
    vectors = work / "vectors.rs"
    vectors.write_text(base_src.replace("fn main() {","fn scheduler_baseline() {")
                       + (HERE / "response_authority_vectors.rs").read_text())
    deps = ["-L", f"dependency={verus.parent}"]
    erased = ["--edition=2021", "--crate-type", "rlib", *deps, "--extern", f"vstd={verus.parent}/libvstd.rlib",
              "--out-dir", work]
    capture([rustc, *erased, "--crate-name","confined_boundary",BOUNDARY / "lib.rs"],work)
    bound = ["--extern", f"confined_boundary={work}/libconfined_boundary.rlib"]
    capture([rustc, *erased, "--crate-name", "application_scheduler", *bound,root],work)
    capture([rustc, "--edition=2021", *deps,"-L", f"dependency={work}", *bound, "--extern",
             f"application_scheduler={work}/libapplication_scheduler.rlib",vectors,"-o",work/"vectors"],work)
    _, output = capture([work / "vectors"],work)
    if output.strip() != EXPECTED:
        raise ValueError("different service vector coverage")
    controls(work,root,flags,count)
    inputs = [Path(__file__), PREDECESSOR, COMPOSE, HERE / "check_application_scheduler.py", base_path,
              HERE / "response_authority_vectors.rs", *(HERE / name for name in EXTRA)]
    return {"verified_service_including_scheduler": count, "verified_production_boundary":boundary_count,
            "runtime":output.strip(),"rejected_semantic_controls":sorted(CONTROLS),
            "production_boundary_sha256":{str(p.relative_to(ROOT)):sha(p) for p in sorted(BOUNDARY.rglob("*.rs"))},
            "input_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs},
            "staged_sha256":{p.name:sha(p) for p in sorted(root.parent.glob("*.rs"))},
            "tool_sha256":{n:sha(verus.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")}}


def check(work, verus, rustc):
    boundary_work = work / "verified"
    boundary_work.mkdir()
    count = strict([verus,"--crate-type","lib","--crate-name","confined_boundary","--no-cheating",
                    "--triggers-mode","silent","--num-threads","4","--compile","--export",boundary_work/"boundary.vir",
                    "--out-dir",boundary_work,BOUNDARY/"lib.rs"],work)
    return execute(work,verus,rustc,boundary_work,count)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(work),args.verus.resolve(),args.rustc),indent=2,sort_keys=True))
