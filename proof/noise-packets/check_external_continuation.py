"""Replay the registered-owner grant and the packet game's class-miss continuation."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_application_scheduler import check_hash, stage_scheduler
from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OWNED = ROOT / "proof/ideal-attestation"


def stage_owned(work):
    code = ("import sys; from pathlib import Path; sys.path.insert(0,sys.argv[1]); "
            "from check_owned import stage; import json; print(json.dumps(stage(Path(sys.argv[2]))))")
    _, output = capture([sys.executable,"-c",code,OWNED,work],work)
    expected = json.loads((OWNED / "owned-evidence.json").read_bytes())["proof"]
    for k, v in json.loads(output).items():
        if expected[k] != v:
            raise ValueError("different measured service prefix")
    p = work / "src/effects.rs"
    source = p.read_text()
    if not source.endswith("\n}\n}\n}\n"):
        raise ValueError("different owned module end")
    p.write_text(source[:-4] + (HERE / "external_grant.rs").read_text() + "}\n}\n")
    return work/"src/lib.rs"


def stage_external(work):
    root=stage_scheduler(work)
    parts={
        "flight_stream.rs": """
impl FirstRead {
    pub(crate) fn external_first(&self)->(v:Option<[u8;48]>)
        requires self.valid(),
        ensures v matches Some(p) ==> p@==self.wire().skip(4) && self.wire().len()==52,
    {
        if self.bytes.len()!=52 {return None;}
        let mut p=[0u8;48]; p.copy_from_slice(&self.bytes[4..]); Some(p)
    }
}
""",
        "first_read_pool.rs": """
impl<G:HandshakeOracle,P:PublicProjection> ReadPool<G,P> {
    pub(crate) fn external_first(&self,id:usize)->(v:Option<[u8;48]>)
        requires self.valid(),
        ensures v matches Some(p) ==> self.slot(id) matches SlotView::Buffered(w) && w.len()==52 && p@==w.skip(4),
    {
        if id>=self.slots.len() {return None;}
        assert(self.slots@[id as int].valid_at(id as int));
        match &self.slots[id] {Cell::Reading(r,_)=>r.external_first(),_=>None}
    }
}
""",
        "flight_sessions.rs": """
impl<G:HandshakeOracle,P:PublicProjection> Sessions<G,P> {
    pub(crate) fn external_first(&self,id:usize)->(v:Option<[u8;48]>)
        requires self.valid(),
        ensures v matches Some(p) ==> self.slot(id) matches first_read_pool::SlotView::Buffered(w)
            && w.len()==52 && p@==w.skip(4),
    {self.readers.external_first(id)}
}
""",
    }
    parts["application_lane.rs"] = """
impl Lane {
    pub(crate) proof fn external_flushed(&self)
        requires self.valid(), self.stage()==Stage::Flushing(Phase::SecondFlight),
        ensures self.prefix()==self.writer_wire(),
    {if let State::Write(_,w)=self.state {w.bounds();}}
}
"""
    for name, source in parts.items():
        p=root.with_name(name)
        p.write_text(p.read_text()+"\nverus! {\n"+source+"}\n")
    extra="""final(self).external_outputs()==old(self).external_outputs(),
            out matches Some(r) ==> {
                let e=final(self).external_exchanges().last();
                let w=old(self).external_first_slot(id)->Buffered_0;
                &&& final(self).external_exchanges()==old(self).external_exchanges().push(e)
                &&& e.0==r.call && e.2==r.reply && e.1.key@==w.subrange(4,36) && e.1.tag@==w.subrange(36,52)
                &&& r.matched==first::flight_history::member::<P>(old(self).external_outputs(),id,e.1.key)
            },
            """
    s=root.read_text()
    anchor="out matches Some(r) ==> r.call.context == id && r.call.channel == Input::ResponderFlight,"
    if s.count(anchor)!=1: raise ValueError("different scheduler responder signature")
    write_post="out matches Outcome::Bytes(b) ==> (b.len() > 0 ==> event is Write"
    before,rest=s.split("    fn advance(",1)
    advance,step=rest.split("    pub fn step(",1)
    if advance.count(write_post)!=1 or step.count(write_post)!=1: raise ValueError("different writer sites")
    advance=advance.replace(write_post,"event is Write ==> final(book).wire(id)==old(book).wire(id),\n            "+write_post)
    step=step.replace(write_post,"event is Write ==> final(self).writer_wire(side,id)==old(self).writer_wire(side,id),\n            "+write_post)
    s=before+"    fn advance("+advance+"    pub fn step("+step
    root.write_text(s.replace(anchor,extra+anchor)+"\n"+(HERE/"external_continuation.rs").read_text())
    return root


GRANT_CONTROLS = {
    "drop_owner_identity": ("if self.owner.client!=owner.client || self.owner.attempt!=owner.attempt", "if self.owner.attempt!=owner.attempt"),
    "skip_registered_plaintext": ("|| !crate::policy::same_bytes(&self.request,opened)", "|| false"),
    "substitute_private_output": ("let (label,record)=answer.receive()?;", "let (label,mut record)=answer.receive()?; record.push(0);"),
}

PACKET_CONTROLS = {
    "grant_on_class_hit": ("(Some(first),Some(r)) if !r.matched =>", "(Some(first),Some(r)) =>"),
    "swap_returned_directions": ("Some(Material{first,second,receive,send})", "Some(Material{first,second,receive:send,send:receive})"),
    "release_after_failed_second_flight_flush": ("if ok && matches!(r,Outcome::Applied(true))", "if matches!(r,Outcome::Applied(true))"),
    "open_with_response_key": ("primitive.import(&self.material.receive)", "primitive.import(&self.material.send)"),
    "swap_request_grant_operand": ("&packet,&wire,&plain)?", "&packet,&plain,&wire)?"),
    "allow_failed_response_flush": ("if !ok || !matches!(self.writer.status()", "if !matches!(self.writer.status()"),
    "verify_receipt_against_its_own_bytes": ("let digest=D::digest(&self.ciphertext);", "let digest=D::digest(&bytes);"),
}

EXPECTED = "14 class, grant, transcript, transport, flush and receipt cases; isolated honest writer"


def reject(work, target, controls, cmd, *, full_count=None):
    s=target.read_text()
    for name,(old,new) in controls.items():
        if s.count(old)!=1:
            raise ValueError("ambiguous mutation: "+name)
        pos=s.index(old)
        methods=list(re.finditer(r"^\s*(?:pub(?:\(crate\))? )?fn (\w+)\b",s,re.M))
        start=max(m.start() for m in methods if m.start()<=pos)
        end=next((m.start() for m in methods if m.start()>pos),len(s))
        lo,hi=s.count("\n",0,start)+1,s.count("\n",0,end)+1
        target.write_text(s.replace(old,new))
        try:
            status,log=capture(cmd,work,ok=False)
        finally:
            target.write_text(s)
        locations=re.findall(r"^error: (?:postcondition not satisfied|precondition not satisfied|assertion failed)"
                             r"\n\s*--> [^\n]*"+re.escape(target.name)+r":(\d+):\d+",log,re.M)
        count=str(full_count-1) if full_count else r"\d+"
        scope="" if full_count else re.escape(" (partial verification with `--verify-*`)")
        if (not status or not any(lo<=int(n)<hi for n in locations)
                or not re.search(r"^verification results:: "+count+r" verified, 1 errors?"+scope+r"$",log,re.M)
                or re.search(r"timeout|timed out|rlimit|resource limit|error\[E",log,re.I)):
            raise ValueError(f"expected semantic failure at {name}\n{log}")


def pins():
    import query_resources
    packet=query_resources.underlying()
    game=query_resources.generate()
    markers = [
        "if not(honest_session_r) then",
        "out(c_resp2init_send, (E_r_pub_sent, payload2_enc, Leak(T_r_recv, T_r_send), packet_frame(packet_join(G_to_bitstring(E_r_pub_sent), payload2_enc))))",
        "else",
        "out(c_resp2init_send, (E_r_pub_sent, payload2_enc, Ok, packet_frame(packet_join(G_to_bitstring(E_r_pub_sent), payload2_enc))));",
    ]
    compact=" ".join(re.sub(r"\(\*.*?\*\)"," ",game,flags=re.S).split())
    if compact.count(" ".join(markers))!=1: raise ValueError("different generated class-miss release")
    predecessor=HERE/"application_scheduler_evidence.json"
    check_hash(predecessor,"05fc04f0e21139e895d07590df3e39c8ba0d4743ecd238260939ce62ad710efe")
    for n in ["check_application_scheduler.py","check_executable_observer.py"]:
        check_hash(HERE/n,json.loads(predecessor.read_bytes())["input_sha256"][str((HERE/n).relative_to(ROOT))])
    owned=OWNED/"owned-evidence.json"
    check_hash(owned,"ba0c9629b0b9e0d29b0dda867f075a9086790ffc0c68a957a0364547d1edd9b8")
    prior=json.loads(owned.read_bytes())["repository_inputs"]
    for p in [*(ROOT/"tee/boundary/src").glob("*.rs"),
              *(OWNED/name for name in ["check.py","check_prelude.py","check_owned.py","prelude.rs.in","owned.rs.in"])]:
        check_hash(p,prior[str(p.relative_to(ROOT))])
    return packet["game_sha256"]


def validate(work, owned_root, bound_count, verus, rustc):
    game=pins()
    if bound_count!=699: raise ValueError("different owned boundary verification count")
    build=owned_root.parent.parent
    root=stage_external(work)
    base=[verus,"--crate-type","lib","--no-cheating","--num-threads","3","--triggers-mode","silent","--out-dir",work]
    flags=[*base,"--crate-name","external_continuation",
           "--import",f"confined_boundary={build}/boundary.vir","--extern",f"confined_boundary={build}/libconfined_boundary.rlib"]
    count=strict([*flags,root],work)
    if count!=186: raise ValueError(f"expected 186 scheduler and continuation items, got {count}")
    dep=["-L",f"dependency={verus.parent}"]
    lib=[rustc,"--edition=2021","--crate-type","rlib","--out-dir",work,*dep,"--extern",f"vstd={verus.parent}/libvstd.rlib"]
    capture([*lib,"--crate-name","confined_boundary",owned_root],work)
    own=["--extern",f"confined_boundary={work}/libconfined_boundary.rlib"]
    capture([*lib,"--crate-name","external_continuation",*own,root],work)
    vectors=HERE/"external_continuation_vectors.rs"
    capture([rustc,"--edition=2021",*dep,"-L",f"dependency={work}",*own,"--extern",
             f"external_continuation={work}/libexternal_continuation.rlib",vectors,"-o",work/"vectors"],work)
    _,runtime=capture([work/"vectors"],work)
    if runtime.strip()!=EXPECTED: raise ValueError("different continuation runtime coverage")
    reject(work,root,PACKET_CONTROLS,[*flags,root],full_count=count)
    # The full boundary was verified under --no-cheating above. Verus only
    # permits module selection for a deliberately partial negative run.
    targeted = [flag for flag in base if flag != "--no-cheating"]
    reject(work,owned_root.with_name("effects.rs"),GRANT_CONTROLS,
           [*targeted,"--crate-name","confined_boundary","--verify-only-module","effects::measured_prelude::owned",owned_root])
    files=[Path(__file__),HERE/"external_grant.rs",HERE/"external_continuation.rs",vectors,
           HERE/"application_scheduler_evidence.json",HERE/"length-dummy-evidence.json",HERE/"query_resources.py",
           HERE/"check_application_scheduler.py",OWNED/"owned-evidence.json"]
    return {"verified_owned_boundary":bound_count,"verified_scheduler_and_continuation":count,
            "runtime":runtime.strip(),"generated_game_sha256":game,
            "rejected_semantic_controls":sorted([*GRANT_CONTROLS,*PACKET_CONTROLS]),
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in files},
            "staged_scheduler_sha256":{p.name:sha(p) for p in sorted(root.parent.glob("*.rs"))},
            "staged_boundary_sha256":{p.name:sha(p) for p in sorted(owned_root.parent.glob("*.rs"))},
            "tools_sha256":{n:sha(verus.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")}}


def check(work,verus,rustc):
    pins()
    build=work/"owned"
    build.mkdir()
    entry=stage_owned(build)
    count=strict([verus,"--crate-type","lib","--crate-name","confined_boundary","--no-cheating","--triggers-mode","silent",
                  "--num-threads","4","--compile","--export",build/"boundary.vir","--out-dir",build,entry],work)
    return validate(work,entry,count,verus,rustc)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    ap.add_argument("--rustc",default="rustc")
    args=ap.parse_args()
    if not args.verus: ap.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.verus.resolve(),args.rustc),indent=2,sort_keys=True))
