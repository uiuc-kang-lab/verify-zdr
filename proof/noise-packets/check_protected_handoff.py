"""Verify the protected handoff against addressed, byte-exact handshake histories."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_protected_receipt_work as previous
from check_application_scheduler import check_hash
from check_executable_observer import capture, sha, strict

HERE, ROOT = previous.HERE, previous.ROOT
BOUNDARY = ROOT / "tee/boundary/src"
EVIDENCE = HERE / "protected_receipt_work_evidence.json"


def change(text, old, new):
    if text.count(old) != 1:
        raise ValueError("ambiguous stage site: " + old)
    return text.replace(old, new)


def stage_boundary(work):
    receipt=HERE/"response_authority_evidence.json"
    check_hash(receipt,"90db643daa137c8c531d7ed66074a31f2466c830d1f0a398c446431c5fee8a5b")
    expected=json.loads(receipt.read_bytes())["production_boundary_sha256"]
    if set(expected)!={str(p.relative_to(ROOT)) for p in BOUNDARY.rglob("*.rs")}:
        raise ValueError("unexpected boundary source set")
    for path,digest in expected.items():
        check_hash(ROOT/path,digest)
    source = work / "boundary-src"
    shutil.copytree(BOUNDARY, source)
    module = source / "noise_nk.rs"
    module.write_text(module.read_text() + (HERE/"protected_handoff_channel.rs").read_text())
    return source/"lib.rs"


def stage(work):
    check_hash(EVIDENCE, "d589d7b87b59f4e31c6b7d624a2fc65979602903a720947971b84340ba587667")
    evidence = json.loads(EVIDENCE.read_bytes())
    for name, digest in evidence["input_sha256"].items():
        check_hash(ROOT/name, digest)
    root = previous.stage(work)
    for name,digest in evidence["staged_sha256"].items():
        check_hash(root.with_name(name),digest)
    history = root.with_name("flight_history.rs")
    src = history.read_text()
    empty = "requires game.outputs().len() == 0, game.exchanges().len() == 0,"
    src = change(src, empty, empty + " game.applications().len()==0,")
    src = change(src, "type Reply: Copy;", "type Reply: Copy + crate::SecondReply;")
    src = change(src, "    rows: Vec<Row>,", """    rows: Vec<Row>,
    public_firsts:Vec<(Call,FirstFlight)>,
    public_answers:Vec<(Call,FirstFlight,Option<FirstFlight>)>,
    public_finishes:Vec<(Call,FirstFlight)>,""")
    src = change(src, "        &&& self.index_matches_outputs()", """        &&& self.index_matches_outputs()
        &&& self.public_firsts@==self.outputs()
        &&& self.public_answers@==answers(self.exchanges())
        &&& self.public_finishes@==finished(self.applications())
        &&& self.public_finishes.len()<=self.driver.queries(Input::InitiatorFinish)""")
    src = change(src, "        Self { driver: Driver::new", "        assert(game.outputs() =~= Seq::empty());\n        assert(finished(game.applications())==Seq::empty());\n        assert(answers(game.exchanges()) =~= Seq::empty());\n        Self { driver: Driver::new")
    src = change(src, "game, rows: Vec::new(), projection:", "game, rows: Vec::new(), public_firsts:Vec::new(), "
                 "public_answers:Vec::new(),public_finishes:Vec::new(), projection:")
    src = change(src, "        self.rows.push(Row", "        self.public_firsts.push((call,flight));\n        self.rows.push(Row")
    src = change(src, "        let reply = self.game.respond(call, peer);", """        let reply = self.game.respond(call, peer);
        let packet=match reply {Some(r)=>Some(crate::SecondReply::flight(&r)),None=>None};
        self.public_answers.push((call,peer,packet));
        assert(self.public_answers@ =~= answers(self.exchanges()));""")
    src = change(src, "        let output = self.game.apply(call, input);", """        let ghost prior=self.applications();
        let second=match &input {In::Finish(p)=>Some(*p),_=>None};
        let output = self.game.apply(call, input);
        if let Some(p)=second {
            if matches!(output,Out::FinishOk) {self.public_finishes.push((call,p));}
        }
        assert(self.applications().drop_last() =~= prior);
        assert(self.public_finishes@==finished(self.applications()));""")
    history.write_text(src+(HERE/"protected_handoff_history.rs").read_text())
    for file, cls, member, path in (("first_read_pool.rs","ReadPool","history","flight_stream::flight_history"),
                                    ("flight_sessions.rs","Sessions","readers","flight_stream::flight_history")):
        mod = root.with_name(file)
        mod.write_text(change(mod.read_text(),empty,empty+" game.applications().len()==0,")+f"""
verus! {{
impl<G:HandshakeOracle,P:PublicProjection> {cls}<G,P> {{
    pub(crate) fn matched_transcript(&self,a:usize,c:usize,f:FirstFlight,s:FirstFlight)->(ok:bool)
        requires self.valid(),
        ensures ok=={path}::source(self.outputs(),self.exchanges(),self.applications(),a,c,f,s),
    {{self.{member}.matched_transcript(a,c,f,s)}}
}}
}}
""")
    src=root.read_text()
    src=change(src,"        requires s.valid(), handler.ready(),","        where C:TranscriptTransport,T:TranscriptTransport\n"
               "        requires s.valid(), handler.ready(),")
    src=change(src,"client.session()==service.session(),client.transcript()==service.transcript(),",
               "client.session()==service.session(),")
    src=change(src,"            &&& Self::enrolled(&s,attempt,context)","            &&& s.joins(attempt,context,client.transcript())"
               " && client.transcript()==service.transcript()\n            &&& Self::enrolled(&s,attempt,context)")
    src=change(src,"        if s.sessions.registered_context(attempt)!=Some(context)", """        if !s.joins_endpoints(attempt,context,&client,&service) {return None;}
        if s.sessions.registered_context(attempt)!=Some(context)""")
    root.write_text(src + (HERE / "protected_handoff.rs").read_text())
    return root

EXPECTED = "2 protected admissions, 12 handoff rejections, permissive finish oracle, 3 attempts over 2 contexts"


def runtime(work, verus, rustc, root, library):
    base = (HERE/"application_scheduler_vectors.rs").read_text().split("fn requests() {",1)[0]
    base = change(base,"key: [c.session as u8; 32]", "key: repeat_key(c)")
    common = (HERE/"response_authority_vectors.rs").read_text().split("fn trial(",1)[0]
    test = work/"handoff_vectors.rs"
    test.write_text(base+common+(HERE/"protected_handoff_vectors.rs").read_text())
    deps = ["-L", f"dependency={verus.parent}", "-L", f"dependency={work}"]
    flags = ["--edition=2021", "--crate-type","rlib",*deps,"--out-dir",work,"--extern",f"vstd={verus.parent}/libvstd.rlib"]
    capture([rustc,*flags,"--crate-name","confined_boundary",library],work)
    bound=["--extern",f"confined_boundary={work}/libconfined_boundary.rlib"]
    capture([rustc,*flags,*bound,"--crate-name","application_scheduler",root],work)
    capture([rustc,"--edition=2021",*deps,*bound,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib",
             test,"-o",work/"vectors"],work)
    _, log=capture([work/"vectors"],work)
    if log.strip()!=EXPECTED:
        raise ValueError("unexpected handoff schedule coverage")
    return log.strip()


CONTROLS = {
    "rewrite_published_attempt": ("flight_history.rs","first","self.public_firsts.push((call,flight));",
        "self.public_firsts.push((Call{session:0,..call},flight));"),
    "replace_responder_first_tag": ("flight_history.rs","responder","self.public_answers.push((call,peer,packet));",
        "self.public_answers.push((call,FirstFlight{tag:[0;16],..peer},packet));"),
    "use_first_as_responder_reply": ("flight_history.rs","responder","Some(r)=>Some(crate::SecondReply::flight(&r))",
        "Some(_)=>Some(peer)"),
    "substitute_finish_tag": ("flight_history.rs","application","self.public_finishes.push((call,p));",
        "self.public_finishes.push((call,FirstFlight{tag:[0;16],..p}));"),
    "ignore_competing_same_context_attempt": ("flight_history.rs","matched_transcript","if call.session!=a {",
        "if call.session!=a && false {"),
    "search_wrong_attempt": ("application_scheduler.rs","joins_endpoints","self.sessions.matched_transcript(a,c,f,s)",
        "self.sessions.matched_transcript(0,c,f,s)"),
    "search_wrong_context": ("application_scheduler.rs","joins_endpoints","self.sessions.matched_transcript(a,c,f,s)",
        "self.sessions.matched_transcript(a,0,f,s)"),
    "skip_service_second_packet": ("application_scheduler.rs","joins_endpoints"," || !first::flight_history::equal_flight(s,rs)", ""),
}


def reject(work, root, flags):
    result = {}
    for name,(file,method,old,new) in CONTROLS.items():
        path=root.with_name(file)
        src=path.read_text()
        mutated=change(src,old,new)
        pos=src.index(old)
        functions=list(re.finditer(r"^\s*(?:pub(?:\(crate\))? )?(?:(?:open |closed )?spec |proof )?fn (\w+)",src,re.M))
        idx=max(i for i,m in enumerate(functions) if m.start()<=pos)
        if functions[idx][1]!=method:
            raise ValueError("mutation no longer inside "+method)
        start=src.count("\n",0,functions[idx].start())+1
        end=src.count("\n",0,functions[idx+1].start())+1 if idx+1<len(functions) else src.count("\n")+2
        path.write_text(mutated)
        try:
            status,log=capture([*flags,root],work,ok=False)
        finally:
            path.write_text(src)
        failures=re.findall(r"^error: (assertion failed|postcondition not satisfied|invariant not satisfied[^\n]*)"
                            r"\n\s*--> [^\n]*"+re.escape(file)+r":(\d+):\d+",log,re.M)
        localized=sorted({kind for kind,line in failures if start<=int(line)<end})
        if (not status or not localized or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?$",log,re.M)
                or re.search("partial verification|timed out|timeout|rlimit|resource limit|error\\[E",log,re.I)):
            raise ValueError("wrong semantic rejection for "+name+"\n"+log)
        result[name]={"method":method,"diagnostics":localized}
    return result


def run(work,verus,rustc):
    root=stage(work)
    library=stage_boundary(work)
    exported=work/"exported"
    exported.mkdir()
    expected_tools=json.loads(EVIDENCE.read_bytes())["tools_sha256"]
    for name,digest in expected_tools.items():
        check_hash(verus.parent/name,digest)
    flags=[verus,"--crate-type","lib","--no-cheating","--triggers-mode","silent","--num-threads","4"]
    count_boundary=strict([*flags,"--crate-name","confined_boundary","--compile","--export",exported/"boundary.vir",
                           "--out-dir",exported,library],work)
    scheduler_flags=[*flags,"--crate-name","protected_handoff","--import",f"confined_boundary={exported}/boundary.vir",
                     "--extern",f"confined_boundary={exported}/libconfined_boundary.rlib","--out-dir",work]
    count_joint=strict([*scheduler_flags,root],work)
    if (count_boundary,count_joint)!=(683,228):
        raise ValueError(f"unexpected handoff proof coverage {count_boundary}/{count_joint}")
    observed=runtime(work,verus,rustc,root,library)
    controls=reject(work,root,scheduler_flags)
    inputs=[Path(__file__), EVIDENCE, HERE/"check_protected_receipt_work.py",HERE/"application_scheduler_vectors.rs",
            HERE/"response_authority_vectors.rs",HERE/"response_authority_evidence.json",BOUNDARY/"noise_nk.rs",
            *(HERE/f"protected_handoff{suffix}.rs" for suffix in ("","_channel","_history","_vectors"))]
    return {"verified_boundary_with_getter":count_boundary,"verified_handoff_including_scheduler":count_joint,
            "runtime":observed,"semantic_controls":controls,"tools_sha256":expected_tools,
            "staged_sha256":{p.name:sha(p) for p in sorted(root.parent.glob("*.rs"))},
            "staged_noise_nk_sha256":sha(library.with_name("noise_nk.rs")),
            "input_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    if not args.verus: parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(run(Path(tmp),args.verus.resolve(),args.rustc),sort_keys=True,indent=2))
