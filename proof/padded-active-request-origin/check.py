"""Strictly verify the original two endpoints and the responder query at an invocation."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
BASE = PROOF / "padded-active-response-origin/evidence.json"
TOOLS = PROOF / "padded-rank-joint-law/check.py"
DRIVER = PROOF / "padded-vm2-interruption-proof/check.py"
CONTROLS = [
    ("bind_other_client_record", "publish", "record:Ghost(c.request_record())", "record:Ghost(Seq::empty())"),
    ("open_another_ciphertext", "invoke", "tuple:Ghost(fields(ch,wire@.skip(4)", "tuple:Ghost(fields(ch,wire@.skip(5)"),
    ("report_another_handler_owner", "invoke", "let r=Released{owner,", "let r=Released{owner:(owner.1,owner.0,owner.2),"),
    ("omit_later_matching_send", "attribution", "(exists|i:int|0<=i<suffix.len() && matching(#[trigger] suffix[i],r))", "false"),
    ("ignore_alternate_sender", "attribution", "matching(event(h[i]),r) && !authorized(h,r,i)", "false"),
    ("admit_unequal_source_tuple", "matched_admission", "r.addr()==s.addr(), s.fields()==r.fields()", "r.addr()==s.addr()"),
]


def check(work):
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    driver = runpy.run_path(str(DRIVER))
    tools = runpy.run_path(str(TOOLS))
    identity = tools["tools_identity"](verifier)
    sha = tools["sha"]
    frozen = json.loads(BASE.read_bytes())
    pins = dict(frozen["inputs_sha256"])
    app = PROOF / "padded-interleaved-application/evidence.json"
    for path,digest in json.loads(app.read_bytes())["inputs_sha256"].items():
        if pins.setdefault(path,digest)!=digest:
            raise ValueError("conflicting source: "+path)
    for path in (BASE, app, HERE / "admission.rs", HERE / "request.rs", HERE / "stage.py", HERE / "check.py"):
        pins[str(path.relative_to(ROOT))] = sha(path)
    def validate():
        for path, digest in pins.items():
            if sha(ROOT / path) != digest:
                raise ValueError("input changed: " + path)
    validate()
    boundary, count = driver["boundary"](work, verifier)
    stage = runpy.run_path(str(HERE / "stage.py"))
    lib = stage["stage"](work)
    staged = {str(p.relative_to(work)): sha(p) for p in work.rglob("*.rs")}
    flags = [verifier, "--crate-type", "rlib", "--edition=2021", "--rlimit", "50", "--num-threads", "1",
             "--triggers-mode", "silent", "--extern", f"confined_boundary={boundary}/libconfined_boundary.rlib",
             "--import", f"confined_boundary={boundary}/confined_boundary.vir"]
    article = driver["strict"]([*flags, "--crate-name","endpoint_origin","--export",work/"endpoint.vir","--no-cheating", "--compile", lib], work)
    native = runpy.run_path(str(PROOF / "padded-cutoff-schedule/native.py"))
    roster, closure = native["exports"](work,boundary,verifier)
    with native["checkout_reads"]() as reads:
        app_lib = stage["dynamic"](work/"application",native)
    for path in reads:
        if path.is_file():
            pins.setdefault(str(path.relative_to(ROOT)),sha(path))
    for path,digest in closure["inputs_sha256"].items():
        if pins.setdefault(path,digest)!=digest:
            raise ValueError("conflicting native source: "+path)
    staged.update({str(p.relative_to(work)): sha(p) for p in (work/"application").rglob("*.rs")})
    app_flags = [*tools["flags"](verifier,boundary,roster),"--extern",f"endpoint_origin={work}/libendpoint_origin.rlib",
                 "--import",f"endpoint_origin={work}/endpoint.vir"]
    joined = driver["strict"]([*app_flags,"--no-cheating","--compile",app_lib],work/"application")
    target = lib.with_name("request_origin.rs")
    original = target.read_text()
    rejected = []
    planner = app_lib.with_name("admission.rs")
    control_rows=[(target,flags,lib,"request_origin",*c) for c in CONTROLS]
    control_rows.append((planner,app_flags,app_lib,"admission","credit_wrong_retained_record","response",
                         "u.seats[i as int].request==Some(s.bytes())","u.seats[i as int].request.is_some()"))
    for target,verify_flags,crate,module,label,function,old,new in control_rows:
        original=target.read_text()
        if original.count(old) != 1:
            raise ValueError("control anchor: " + label)
        target.write_text(original.replace(old, new))
        code, output = driver["run"]([*verify_flags, "--verify-only-module", module, "--verify-function", function, crate], work)
        target.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output, re.M)
        if (code != 1 or not error or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
                or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
            raise ValueError(label + "\n" + output[-4500:])
        rejected.append({"mutation": label, "function": function, "rejection": error[1]})
    validate()
    return {"verified": {"boundary": count, "endpoints": article,"dynamic_application":joined,"roster":closure["verified"]}, "strict_flags": ["--no-cheating", "--compile"],
            "semantic_controls": rejected, "inputs_sha256": pins, "staged_sha256": staged,
            "packet_game_sha256": frozen["packet_game_sha256"], "toolchain": identity}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
