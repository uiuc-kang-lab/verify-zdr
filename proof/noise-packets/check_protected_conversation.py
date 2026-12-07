"""Join the addressed service permit and the production client receipt verdict in one scheduler."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import check_response_authority as service
from check_executable_observer import capture, sha, strict
from check_application_scheduler import check_hash

HERE, ROOT = service.HERE, service.ROOT
CLIENT = ROOT / "proof/model-decoder"
SERVICE_EVIDENCE = HERE / "response_authority_evidence.json"
CLIENT_EVIDENCE = CLIENT / "client_application_verdict_source_evidence.json"


def stage(work):
    check_hash(SERVICE_EVIDENCE, "90db643daa137c8c531d7ed66074a31f2466c830d1f0a398c446431c5fee8a5b")
    check_hash(CLIENT_EVIDENCE, "1841c3e0f9387393e536189b0b8d1907391a8ff56015b89a5207b6c4ab389423")
    root = service.stage(work)
    proof = json.loads(SERVICE_EVIDENCE.read_bytes())
    for name, h in proof["staged_sha256"].items():
        check_hash(root.with_name(name), h)
    client = json.loads(CLIENT_EVIDENCE.read_bytes())
    adapter = CLIENT / "client_application_verdict.rs"
    check_hash(adapter, client["adapter_sha256"])
    check_hash(service.BOUNDARY / "records.rs", client["parser_sha256"])
    shutil.copyfile(adapter, root.with_name(adapter.name))
    lane = root.with_name("application_lane.rs")
    lane.write_text(lane.read_text() + (HERE / "protected_conversation_lane.rs").read_text())
    root.write_text(root.read_text() + (HERE / "protected_conversation.rs").read_text())
    table = root.with_name("query_driver.rs")
    table.write_text(table.read_text() + (HERE/"protected_conversation_context.rs").read_text())
    for filename, impl, member in (("flight_history.rs","FlightHistory","driver"),
                                   ("first_read_pool.rs","ReadPool","history"),("flight_sessions.rs","Sessions","readers")):
        p = root.with_name(filename)
        p.write_text(p.read_text() + f"""
verus! {{
impl<G: HandshakeOracle,P:PublicProjection> {impl}<G,P> {{
    pub(crate) fn registered_context(&self,attempt:usize)->(owner:Option<usize>)
        ensures owner matches Some(c) ==> c==self.application_label(Input::InitiatorSend,attempt).context,
    {{ self.{member}.registered_context(attempt) }}
}}
}}
""")
    return root

EXPECTED = "seven joint conversations, validated private delivery, protected sends and receives, final receipt flush and nonzero status"


def runtime(work, verus, rustc, root):
    base = (HERE/"application_scheduler_vectors.rs").read_text().split("fn requests() {", 1)[0]
    fixtures = (HERE/"response_authority_vectors.rs").read_text().split("fn trial(",1)[0]
    vectors = work/"vectors.rs"
    vectors.write_text(base + fixtures + (HERE/"protected_conversation_vectors.rs").read_text())
    deps = ["-L", f"dependency={verus.parent}", "-L",f"dependency={work}"]
    flags = ["--edition=2021","--crate-type","rlib",*deps,"--extern",f"vstd={verus.parent}/libvstd.rlib","--out-dir",work]
    capture([rustc,*flags,"--crate-name","confined_boundary",service.BOUNDARY/"lib.rs"],work)
    external = ["--extern",f"confined_boundary={work}/libconfined_boundary.rlib"]
    capture([rustc,*flags,"--crate-name","application_scheduler",*external,root],work)
    capture([rustc,"--edition=2021",*deps,*external,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib",
             vectors,"-o",work/"vectors"],work)
    _, output = capture([work/"vectors"],work)
    if output.strip()!=EXPECTED:
        raise ValueError("unexpected protected conversation coverage")
    # Rust privacy and ownership survive proof erasure. Compile these inside
    # the external fixture crate, which has the same privileges as a caller.
    privacy = work/"private_caller.rs"
    privacy.write_text(vectors.read_text() + """
fn read_from_wire(v: Control<'_>) { let _ = v.deliver(); }
fn rewrite_wire(v: Control<'_>) { let _ = v.inner; }
fn twice(t: application_scheduler::PrivateOwner<Recorder,Identity,TestDigest,PrivateTransport,PrivateTransport,PrivateHandler>) {
    let _ = t.deliver(); let _ = t.deliver();
}
""")
    status,log=capture([rustc,"--edition=2021",*deps,*external,"--extern",
        f"application_scheduler={work}/libapplication_scheduler.rlib","--emit=metadata",privacy],work,ok=False)
    for reason in ("error[E0599]: no method named `deliver`", "error[E0616]: field `inner`",
                   "error[E0382]: use of moved value: `t`"):
        if not status or reason not in log:
            raise ValueError("missing Rust privacy or linearity rejection: "+reason+"\n"+log)
    return output.strip()

CONTROLS = {
    "authorize_any_client_id": ("&mut lane,cipher.len(),count,&plain,&self.request_id",
                                "&mut lane,cipher.len(),count,&plain,&[0u8;8]"),
    "release_before_flush": ("if self.conversation.released {self.conversation.pending}",
                             "if self.conversation.pending.is_some() {self.conversation.pending}"),
    "foreign_game_context": ("s.sessions.registered_context(attempt)!=Some(context)", "false"),
    "inject_private_decision": ("Event::Write(_)|Event::Read(_)|Event::Flush(_)=>{}",
                                "Event::ReceiptDecision(_)|Event::Write(_)|Event::Read(_)|Event::Flush(_)=>{}"),
}

def check(work, verus, rustc):
    boundary = work/"boundary"
    boundary.mkdir()
    common = [verus,"--crate-type","lib","--no-cheating","--triggers-mode","silent","--num-threads","4"]
    n_boundary = strict([*common,"--crate-name","confined_boundary","--compile","--export",boundary/"boundary.vir",
                         "--out-dir",boundary,service.BOUNDARY/"lib.rs"],work)
    if n_boundary != 682:
        raise ValueError("unexpected production proof count")
    root = stage(work)
    flags = [*common,"--crate-name","protected","--import",f"confined_boundary={boundary}/boundary.vir",
             "--extern",f"confined_boundary={boundary}/libconfined_boundary.rlib",root]
    checked = strict(flags,work)
    source = root.read_text()
    for label,(old,new) in CONTROLS.items():
        if source.count(old)!=1:
            raise ValueError(f"ambiguous proof control {label}")
        root.write_text(source.replace(old,new))
        try:
            status,log=capture(flags,work,ok=False)
        finally:
            root.write_text(source)
        diagnostics=("error: postcondition not satisfied","error: assertion failed")
        if status==0 or not any(s in log for s in diagnostics) or f"{checked-1} verified, 1 errors" not in log:
            raise ValueError(f"{label} did not reject a single verification condition\n{log}")
    observed=runtime(work,verus,rustc,root)
    sources=[Path(__file__),SERVICE_EVIDENCE,CLIENT_EVIDENCE,HERE/"check_response_authority.py",
             HERE/"application_scheduler_vectors.rs",HERE/"response_authority_vectors.rs",CLIENT/"client_application_verdict.rs",
             *(HERE/f"protected_conversation{s}.rs" for s in ("","_lane","_context","_vectors"))]
    return {"verified_joint_items":checked,"verified_production_boundary":n_boundary,"runtime":observed,
            "semantic_controls":sorted(CONTROLS),"erased_api_controls":["wire cannot deliver","wire cannot replace owner","ticket consumed once"],"input_sha256":{str(p.relative_to(ROOT)):sha(p) for p in sources},
            "staged_sha256":{p.name:sha(p) for p in sorted(root.parent.glob("*.rs"))},
            "tool_sha256":{n:sha(verus.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")}}

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.verus.resolve(),args.rustc),indent=2,sort_keys=True))
